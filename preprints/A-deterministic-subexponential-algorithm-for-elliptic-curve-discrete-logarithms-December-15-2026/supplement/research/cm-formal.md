# 在原点重构低次数自同态

本篇改进[小判别式搜索](cm-orders.md)的前处理。设 $E/\mathbb F_q$ 普通，$p\ge5$，$q=p^m$，在短模型 $y^2=x^3+A x+B$ 上作计算。记 $\pi$ 为 $q$ 次 Frobenius，$t=\operatorname{tr}\pi$，$n=3+\lceil\log_2 q\rceil$，$s=\lceil\sqrt n\rceil$。给定整数 $a,v,T,l$，其中 $l\ge1$，满足
$$
 t=2a+vT,\quad q=a^2+avT+v^2 l,\quad D=4l-T^2>0,\quad p\nmid l.       \tag{1}
$$
则 $4q-t^2=v^2D$。由普通性 $p\nmid t$，故 $p\nmid vD$。模 $p$ 看范数式还有 $p\nmid a$。

**候选命题。** 在 $n,l$ 及给定整数位长的固定次多项式位时间与工作位内，可以确定性判定
$$
                 \pi=[a]+[v]\alpha,\qquad
                 \operatorname{tr}\alpha=T,\qquad \deg\alpha=l     \tag{2}
$$
是否有解，有解则给出 $\alpha$ 的两坐标有理式。只在原域作运算，不需要预先构造扭点、作多项式分解或提取二次非剩余。这里对次数 $l$ 按数值计费。与 [Robert 用小扭点比较 Frobenius 商的算法](https://opencryptology.org/2022/1704/versions/20221217T224033Z.pdf#page=4)所讨论的高次数情形有不同的费用口径。

## 1. 不除以小整数的形式群律

在射影坐标的 $Y=1$ 图取 $z=X/Y=x/y$，$u=Z/Y=1/y$。原点为 $(0,0)$，曲线方程给出
$$
             u(z)=z^3+A z u(z)^2+B u(z)^3=z^3+O(z^7).
$$
从零开始反复代入即可计算任意截断。对 $z,w$ 写 $x_0=u(z),y_0=u(w)$。两点连线的斜率与截距为
$$
 \lambda=\frac{z^2+zw+w^2+A x_0^2}
               {1-A w(x_0+y_0)-B(x_0^2+x_0 y_0+y_0^2)},\qquad
 c=x_0-\lambda z .
$$
这是将两个曲线方程相减并消去 $z-w$ 得到的形式恒等式。分母的常数项为一。将 $u=\lambda z+c$ 代回三次式，由三个根之和及取负，得到形式群的加法
$$
       F(z,w)=z+w+\frac{c(2A\lambda+3B\lambda^2)}
                                  {1+A\lambda^2+B\lambda^3}.       \tag{3}
$$
取负为 $z\mapsto-z$。该等式在独立变量上成立，分母可逆，故允许取 $z=w$ 或 $w=-z$，也可代入任意零常数项的有限级数。用二进制倍加即可计算形式倍乘 $[j]_F$。

## 2. 唯一确定短截断

取 $L=4l+8$，在 $\mathbb F_q[[z]]/(z^L)$ 内作运算。$\pi$ 的形式参数为 $z^q$，即使 $q<L$ 也保留这一项。若有 (2)，设 $h(z)$ 是 $\alpha$ 的参数，则
$$
        [v]_F(h(z))=F(z^q,[-a]_F(z)),\qquad
                            h'(0)=\delta=-a/v\ne0 .              \tag{4}
$$
$[v]_F$ 的一次项系数是 $v$，因此逐阶回代唯一，无需用阶乘。

也可取最小的 $p^e\ge L$，直接用 $v^{-1}\bmod p^e$ 倍乘右端。理由是 $[p]_F$ 的导数恒零。从 $[p]_F(F(z,w))=F([p]_F(z),[p]_F(w))$ 对 $w$ 求导并令 $w=0$，得到 $[p]_F'(z)F_2(z,0)=0$。这里 $F_2$ 是对第二个变量的偏导，且 $F_2(z,0)$ 是单位。故 $[p]_F$ 无常数项且仅含 $p$ 的倍数次，$[p^e]_F$ 的阶至少 $p^e$。截断环中两种计算同值。无需假设 $l<p$ 或 $4l<q$。

## 3. 恢复有理函数

记 $v_0=1/x=u(z)/z$，$v_1=u(h(z))/h(z)$。二者阶都为二，且 $v_1=\delta^2 v_0+O(z^3)$。由于非零自同态与取负交换，横坐标是 $x$ 的有理函数 $R(x)$，而且其次数等于同态次数。可参看 [MIT 讲义中同源与次数的定义](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec_full.pdf#page=47)。写
$$
       v_1=\frac{N(v_0)}{H(v_0)},\quad
       \deg N,\deg H\le l,\quad N(0)=0,\quad H(0)=1 .
$$
解 $N(v_0)-v_1 H(v_0)\equiv0\bmod z^{4l+1}$ 的线性系统。计算 $v_1$ 时只需要逆转单位 $h(z)/z$，所留精度足够。若有两个解，交叉乘积之差在 $v_0$ 中次数至多 $2l$，非零时在 $z$ 中首阶至多 $4l$，矛盾。故约分后只得到一个有理函数。
$$
             R(x)=\frac{H(1/x)}{N(1/x)},\qquad
             S(x)=R'(x)/\delta .
$$
检查 $N'(0)=\delta^2$、$\deg R=l$ 和
$$
          (x^3+A x+B) S(x)^2=R(x)^3+A R(x)+B .                     \tag{5}
$$
真实自同态的纵坐标是 $y S(x)$，因为 $dx/(2y)$ 的拉回为 $\delta\,dx/(2y)$。反之 (5) 给出一个非常值有理映射，光滑射影曲线上延拓为态射。$R\sim x/\delta^2$ 保证固定原点，故为自同态，且切向标量为 $\delta$。在 $R$ 的极点直接取原点即可。其他点上 $R'$ 也正则。

## 4. 在整条曲线上验收

若 $R=x$，只有 $\pm1$ 两个同态，均与 $D>0$ 矛盾，拒绝。其余情形按加法公式计算 $\alpha-1$ 的横坐标
$$
        R_-(x)=\frac{(x^3+A x+B)(S(x)+1)^2}{(R(x)-x)^2}-R(x)-x .
$$
约分后检查 $\deg R_-=l+1-T$。由[对偶和次数二次型](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec_full.pdf#page=79)，这等价于 $\operatorname{tr}\alpha=T$。因此 $\gamma=[a]+[v]\alpha$ 的迹与次数是 $t,q$。在普通曲线的虚二次域中，具有此迹与范数的元素只有 $\pi$ 和 $\bar\pi$。由 (4)，$d\gamma=a+v\delta=0$，而 $d\bar\pi=t\ne0$，故 $\gamma=\pi$。这给出了 (2) 的完整验收，无需展开次数为 $q$ 的有理函数。

整套计算只用次数 $O(l)$ 的稠密多项式和有限级数、同量级的线性系统及多项式次原域运算。将[小判别式搜索第二节](cm-orders.md#2-不求自同态环的搜索)中的枚举替换为本算法，对每个候选 $D\le 2^{Cs}$、两个符号及至多三种平移，均能以上述方法处理。取通过者中最小的 $D$ 就是实际判别式绝对值，因为每个通过者都给出一个含 $\pi$ 的子序，真实的序也能通过。耗时和工作位均为 $2^{O(s)}$。这使**已在小判别式模型上**的自同态搜索在 $X=\sqrt{n\log_2 n}$ 的尺度下时间常数为零。若需先经过[导子上升](cm-ascent.md)，上升本身仍需独立计费。

## 5. 两类检验

[程序](../../../../experiments/ec-dlog/research/test_cm_formal.py)只在原域作 (3) 至 (5) 及迹与次数验收。另用 Sage 的自同构或素数次商同源列表作独立比对。在十六个正例上对 $v$ 的两个符号核对原域点，共 $1\,608$ 次。部分例子满足 $q<4l+8$，原始 Frobenius 项会直接影响结果。另有三条负例与正例处在相同同源类内，实际自同态环较小，两个符号均被拒绝。见[记录](../../../../experiments/ec-dlog/research/test_cm_formal.log)。独立比对所调用的商同源枚举不参与重构算法的费用估计。
