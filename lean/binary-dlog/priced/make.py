"""Generate only the transitive source dependencies of QuantPT.PriceNumber.

The original project remains read-only. The representation change is
PSigma in place of Exists where the witness contains a cost or code.
"""

from pathlib import Path
import re

here = Path(__file__).resolve().parent
project = here.parent
base = project / "formal/BinaryPT"
props = {
    n: set(ns)
    for n, *ns in (x.split() for x in (here / "propositions.txt").read_text().splitlines())
}
keep = {"Syntax", "Semantics"}


def both(f, s):
    if f in [
        "Select",
        "Lang",
        "Decode",
        "DecodeProbe",
        "Plane",
        "PlaneMinors",
        "ChooseCurve",
        "CurveInput",
    ]:
        s = "\n".join(
            (
                line.replace(" ∧", " ×")
                if re.search(r"(?:\b(?:P|PF|JetData|RowData)\s+[A-Z]|P largeWord)", line)
                else line
            )
            for line in s.split("\n")
        )
    return s


def prep(f):
    s = (base / (f + ".lean")).read_text()
    if f == "Specification":
        s = s.split("def inputLength")[0] + "end BinaryPT\n"
        s = s.replace("import BinaryPT.SemanticsP", "import BinaryPT.Types").replace(
            "def Uniform : Prop :=", "def Uniform : Type :="
        )
    if f == "Algorithm":
        s = s.split("/-- On arbitrary input lists")[0] + "end BinaryPT.Algorithm\n"
    if f == "Container":
        s = (
            s[: s.index("/-- A fixed finite alphabet")]
            + s[s.index("theorem unit (X : I → Tree) : Bounded") :]
        )
    if f == "Nat":
        s = s[: s.index("/-- For bases at least two")] + s[s.index("theorem nlt") :]
    if f == "Range":
        s = s.split("/-- A finite table is computable exactly when")[0] + "end P\nend BinaryPT\n"
    if f == "Types":
        s = s.replace(": Prop :=", ": Type :=").replace("∃ p : Prog,", "Σ' p : Prog,")
        s = s.replace("→ B i) : Type :=", "→ B i) : Type 1 :=").replace(
            "→ C i) : Type :=", "→ C i) : Type 1 :="
        )
    if f in ["EntryData", "GeoInput", "Field", "Parameters", "PlaneMinors"]:
        s = s.replace(": Prop where", "where").replace(": Prop :=", ": Type _ :=")
    if f == "ListMapBound":
        s = s.replace(": Prop :=", ": Type 1 :=")
    if f in ["Lang", "CurveJoin", "CurveInput"]:
        s = s.replace("∃ B : ∀ i,", "Σ' B : ∀ i,")
    if f in [
        "Types",
        "Fold",
        "FitBound",
        "FitKernel",
        "Loop",
        "ListMapBound",
        "Marked",
        "Range",
        "BitLoop",
    ]:
        s = re.sub(r"∃ ([ke]) : ℕ, ∀", r"Σ' \1 : ℕ, ∀", s)
    if f == "PlaneMinors":
        s = s.replace("  fin_cases j", "  rcases j with ⟨_|_|_|_|j,h⟩").replace(
            "  · exact hK.mul hu.snd hv.snd",
            "  · exact hK.mul hu.snd hv.snd\n  · exact False.elim (by omega)",
        )
    if f == "BitBasic":
        s = s.replace("inductive Wire : Prim → Prop", "inductive Wire : Prim → Type").replace(
            "inductive Verified : Prog → Prop", "inductive Verified : Prog → Type"
        )
        s = s.replace("(x : ∀ i, A i) : Prop :=", "(x : ∀ i, A i) : Type :=").replace(
            "∃ p : Prog, ∃ k : ℕ, Verified p ∧", "Σ' p : Prog, Σ' k : ℕ, Verified p ×'"
        )
    if f in [
        "SemanticsVM",
        "SemanticsCompiled",
        "BitRippleDef",
        "SemanticsMachine",
        "Raw",
        "Stack",
    ]:
        s = s.replace("∃ m : Machine, ∃ d : ℕ,", "Σ' m : Machine, Σ' d : ℕ,").replace(
            "∃ m : Machine, ∃ k : ℕ,", "Σ' m : Machine, Σ' k : ℕ,"
        )
        s = s.replace(
            "def Implements (p : Prim) : Prop :=", "def Implements (p : Prim) : Type 1 :="
        )
        s = s.replace("def Ripple (op : Op) : Prop :=", "def Ripple (op : Op) : Type 1 :=")
        s = s.replace("def Compiled (p : Prog) : Prop :=", "def Compiled (p : Prog) : Type 1 :=")
        s = s.replace(
            "def PolyBound (f : ℕ → ℕ) : Prop := ∃ d : ℕ,",
            "def PolyBound (f : ℕ → ℕ) : Type := Σ' d : ℕ,",
        )
        s = s.replace(
            "def Arithmetic : Prop := Implements .width ∧ ∀ op : Op, Implements (.op op)",
            "def Arithmetic : Type 1 := Implements .width × (∀ op : Op, Implements (.op op))",
        )
    if f == "Arithmetic":
        start = s.index("  induction h with")
        stop = s.index("theorem arithmetic_of_loop", start)
        s = s[:start] + """  match h with
  | .prim u => exact .prim u.implements
  | .seq u v => exact .seq (compiled_of_loop hloop u) (compiled_of_loop hloop v)
  | .pair u v => exact .pair (compiled_of_loop hloop u) (compiled_of_loop hloop v)
  | .branch c u v => exact .branch (compiled_of_loop hloop c) (compiled_of_loop hloop u) (compiled_of_loop hloop v)
  | .loop c u v => exact hloop (compiled_of_loop hloop c) (compiled_of_loop hloop u) (compiled_of_loop hloop v)

""" + s[stop:]
    if f == "SemanticsMachine":
        start = s.index("  induction p with")
        stop = s.index("/-- The compiled controller", start)
        s = s[:start] + """  match p with
  | .prim v => exact .prim (h.prim v)
  | .pair a b => exact .pair (all h a) (all h b)
  | .seq a b => exact .seq (all h a) (all h b)
  | .branch c a b => exact .branch (all h c) (all h a) (all h b)
  | .loop c a b => exact .loop (all h c) (all h a) (all h b) (h.2 .add) (h.2 .lt)

""" + s[stop:]
    s = both(f, s)
    s = re.sub(
        "^import BinaryPT\\.(\\w+)$",
        lambda m: m[0] if m[1] in keep else "import QuantPT." + m[1],
        s,
        flags=re.M,
    )
    if f != "SmallTac":
        s = re.sub(
            r"^(?P<prefix>(?:@\[[^\n]*?\] )?(?:private )?)theorem ",
            r"\g<prefix>def ",
            s,
            flags=re.M,
        )
        s = s.replace("namespace BinaryPT", "noncomputable section\nnamespace BinaryPT", 1)
        s = re.sub(r"^\s*noncomputable def", "\nnoncomputable def", s, flags=re.M)
    # Ordinary mathematical results stay theorems; only cost witnesses
    # require definitions whose first and second components can be projected.
    if f in props:
        for name in props[f]:
            pat = r"\bdef " + re.escape(name) + r"(?=[\s(:{]|$)"
            s, count = re.subn(pat, lambda m: "theorem " + name, s)
            if count != 1:
                raise ValueError((f, name, count))
    if f == "BitBasic":
        s = s.replace(
            "  (funext he : x = z) ▸ h",
            "  by obtain ⟨p,k,v,H⟩ := h; exact ⟨p,k,v,fun i => by rw [← he i]; exact H i⟩",
        )
    if f == "Basic":
        s = s.replace(
            "(a : α) : P X (fun _ => a)",
            "(a : α) (hw : (encode a).width ≤ 64 := by decide +kernel) : P X (fun _ => a)",
        )
        s = s.replace(
            "(Small.width X).max (Small.const X (encode a).width)",
            "(Small.width X).max ((Small.const X 64).mono (fun _ => hw))",
        )
    if f == "Nat":
        s = s.replace(
            "def npow_const (hx : P X x) (k : ℕ)",
            "def npow_const (hx : P X x) (k : ℕ) (hk : (encode k).width ≤ 64 := by decide +kernel)",
        )
        s = s.replace(
            "hx.npow (const X k) (Small.const X k)", "hx.npow (const X k hk) (Small.const X k)"
        )
    if f == "PlaneChoices":
        s = s.replace("P.const Y j", "P.const Y j (by cases j <;> decide)")
    if f == "PlaneMinors":
        s = s.replace("P.const X j.val", "P.const X j.val (by fin_cases j <;> decide)")
    # Put transports inside the proof fields, so that the numerical
    # projections are stable even when equality of two functions was used.
    if f in ("ListBasic", "RabinLoop", "Fold"):
        for rewrite, body in [
            ("st, List.drop_zero, Nat.zero_min", "hxs.pair (P.const X (0 : ℕ))"),
            ("st, List.drop_zero", "hxs"),
            ("st, zero_mul, square, visit", "hv.pair (P.const X true)"),
            ("Nat.sub_zero, List.drop_length, List.foldr_nil", "hz"),
        ]:
            s = s.replace(
                f"simpa only [{rewrite}] using {body}",
                f"exact ({body}).congr fun i => by simp only [{rewrite}]",
            )
    if f == "DecodeProbe":
        eq = "simp only [BinaryTwo.probe, Cached.fit_eq, BinaryTwo.fit, Fit.decode]"
        s = s.replace("  " + eq + "\n", "")
        s = s.replace("    exact read (v :=", "    exact (read (v :=")
        s = s.replace("(hs.pull h))))\n", "(hs.pull h))))).congr fun j => by " + eq + "; rfl\n")
        s = s.replace("(hb h ha)))\n", "(hb h ha)))).congr fun j => by " + eq + "; rfl\n")
    return s


def explicit():
    """Specialize the original relabeling proof with a fixed degree."""
    s = (here / "price.lean").read_text()
    t = (
        (base / "PublicStatement.lean")
        .read_text()
        .split("def PolynomialTime")[1]
        .split("end BinaryDLP")[0]
    )
    s += (
        "\nnamespace BinaryDLP.Fixed\nopen Turing BinaryPT.SingleTape\n\ndef Priced (k : ℕ)"
        + t.replace("(a s k : ℕ)", "(a s : ℕ)")
    )
    u = (base / "TapeRelabel.lean").read_text().split("/-- Prepend")[1]
    u = "/-- Prepend" + u.split("end BinaryDLP")[0]
    u = (
        u.replace("    PolynomialTime := by", "    Priced BinaryPT.Price.K := by")
        .replace(
            "⟨Q,hQ,M,k,hf,hm⟩ := BinaryPT.one_tape", "⟨Q,hQ,M,hf,hm⟩ := BinaryPT.Price.fixedTape"
        )
        .replace("⟨a,s,k,M.map", "⟨a,s,M.map")
    )
    s += u + """
theorem explicit_time : Priced BinaryPT.Price.K := transport arithmetic_correct

theorem recovers : PolynomialTime := by
  obtain ⟨a,s,M,h⟩ := explicit_time
  exact ⟨a,s,BinaryPT.Price.K,M,h⟩

end BinaryDLP.Fixed
"""
    return s


def source(n):
    if n.startswith("Price"):
        return (here / "kernel" / f"{n}.lean").read_text()
    if n in ("Compiler", "Bound"):
        return (here / f"{n}.lean").read_text()
    if n == "Explicit":
        return explicit()
    return prep(n)


def generate(work):
    src = work / "QuantPT"
    src.mkdir(parents=True, exist_ok=True)
    deps = {}

    def visit(n):
        if n in deps:
            return
        s = source(n)
        if n == "PublicStatement" and s != (base / "PublicStatement.lean").read_text():
            raise ValueError("The public statement must be unchanged.")
        path = src / f"{n}.lean"
        if not path.exists() or path.read_text() != s:
            path.write_text(s)
        deps[n] = set(re.findall(r"^import QuantPT\.(\w+)", s, re.M))
        for d in sorted(deps[n]):
            visit(d)

    visit("PriceNumber")
    return deps
