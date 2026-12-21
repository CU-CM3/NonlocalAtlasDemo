// One proof step per source claim. The second sentence names the open obligation.
export const notes = {
  'N5-T2.1@1': [
    'On the unit disk with K = 1 and u(y) = y₁², every proposed error bound is exceeded by some three distinct interior nodes using the unique minimum-norm weights exact on affine functions.',
    'This contradicts the arrangement-independent bound as printed. The match to the paper requires reading its assumptions. Convergence on restricted particle families and the simulations remain separate questions.',
    '固定单位圆盘、常数核和 u(y) = y₁²。给定任意误差上界，都能选出三个互异内点，使对仿射函数精确的唯一最小范数权重产生更大误差。',
    '反例只针对原文与排布无关的上界。原文条件与 Lean 的对应仍需人工核对。受限粒子族收敛性和数值实验须分别检查。'],
  'C2-T3.1@1': [
    'Swapping the two variables gives the adjoint pairing for an antisymmetric linear kernel.',
    'Identify the three paper operators and verify their domains and integrability.',
    '交换积分变量，得到反对称线性核的伴随配对。',
    '逐个核实散度、梯度、旋度的算子定义域与可积性。'],
  'C2-T4.1@1': [
    'Interior pairs cancel. The remaining integral uses the interior flux convention.',
    'Justify the restricted measures and the interaction support for each field.',
    '内部点对抵消，只留下内域对交互域的通量。',
    '验证限制测度、各场的支撑和积分条件。'],
  'N2-theorem-2-5@1': [
    'Compactness and uniqueness turn weak identification of cluster points into convergence.',
    'Establish compactness and passage to the limit for the parameter-dependent spaces.',
    '由紧性和极限方程唯一性，从聚点识别推出全列收敛。',
    '在随参数变化的空间中证明紧性和测试极限。'],
  'N2-theorem-2-6@1': [
    'The two variational equations yield Galerkin orthogonality, the Céa estimate and convergence.',
    'Construct both solutions and establish approximation in the energy space for each fixed parameter.',
    '由两个变分方程推出 Galerkin 正交、Céa 最佳逼近界与收敛。',
    '构造两类解，验证固定参数能量空间中的逼近性。'],
  'N2-theorem-2-7@1': [
    'On a fixed mesh, split the form at the cluster point and control the remainder.',
    'Verify admissibility of limits and the three compatibility hypotheses.',
    '固定网格，在聚点处拆分双线性型，并控制余项。',
    '验证聚点的空间归属和三项相容条件。'],
  'N2-theorem-2-9@1': [
    'Approximate fixed tests by discrete ones and identify the limit along a joint path.',
    'Derive the uniform test bound, compactness and consistency from Assumptions 2.1–2.4.',
    '用离散函数逼近固定检验函数，沿联合路径识别极限。',
    '从假设 2.1–2.4 推出统一测试界、紧性与一致性。'],
  'N2-theorem-3-8@1': [
    'Inclusion transfers the scalar P1 test approximation to a larger trial space.',
    'Prove the interpolation bound and compactness for the specified nonlocal norm.',
    '通过子空间包含关系，传递标量 P1 检验函数的逼近性。',
    '在指定非局部范数下建立插值界与紧性。'],
  'N2-theorem-3-11@1': [
    'Continuity of a finite-dimensional isomorphism upgrades convergence to the energy norm.',
    'Establish convergence in the first norm on the actual common mesh.',
    '由有限维空间同构的连续性，把收敛提升至能量范数。',
    '证明共同网格空间中原先范数的收敛。'],
  'N2-theorem-3-12@1': [
    'Closed trial spaces retain cluster points under an extra eventual membership condition.',
    'This special case assumes more than the paper. Derive membership under the original conditions.',
    '在加强条件下，利用闭子空间确定聚点归属。',
    '额外要求序列最终属于每个固定试验空间。仍需处理原条件。'],
  'N2-theorem-3-13@1': [
    'The positive-power residual vanishes when h/δ tends to zero, giving the limit.',
    'Prove the residual bound from the singular kernel and cell projection estimates.',
    '在给定正幂残差界下，用 h/δ 趋零推出收敛。',
    '从奇异核矩与分片常数投影估计建立残差界。'],
  'N2-theorem-4-5@1': [
    'Combine componentwise P1 approximants for tests of the coupled form.',
    'Prove vector compactness, material stability and interpolation estimates.',
    '将分量 P1 逼近组合成耦合型的向量检验函数。',
    '证明向量紧性、材料稳定性和插值误差界。'],
  'S02-theorem-4@1': [
    'The scalar energy inequality and a fourth-moment bound preserve the 2π mass bound.',
    'Derive these inputs for the Fourier system. Supremum and high-order time bounds remain open.',
    '由能量不等式和四次矩界推出平方范数不超过 2π。',
    '从谱系统推导前提，补一致上界与高阶时间积分估计。'],
  'S02-theorem-5@1': [
    'An integrating factor for squared error gives a second-order rate with a cumulative defect bound.',
    'Derive the energy inequality and a uniform defect integral for all truncations.',
    '对误差平方用积分因子，从累积残差界得到二阶收敛率。',
    '推导谱系统能量不等式，建立对所有截断数一致的残差积分界。'],
  'N3-t3-3@1': [
    'Test with the solution to bound the inverse operator norm by the reciprocal coercivity constant.',
    'Construct the zero-mean solution map and prove a Poincaré bound uniform in the horizon.',
    '以解为检验函数，得到逆算子范数不超过强制性常数的倒数。',
    '构造零均值解算子，建立视界一致的 Poincaré 界。'],
  'N3-t3-5@1': [
    'Uniqueness identifies every subsequential limit and yields convergence of the full sequence.',
    'Prove compactness, passage to the Neumann weak equation and definiteness on zero-mean functions.',
    '由唯一性识别每个子列极限，得到全列收敛。',
    '证明紧性、极限弱方程及零均值空间上的正定性。'],
  'N3-t3-10@1': [
    'Apply comparison to both signs of the error to derive a uniform quadratic barrier bound.',
    'Construct the barrier and verify residuals, right Dirichlet collar, smooth extension and comparison.',
    '对正负误差分别使用比较原理，推出逐点统一二阶界。',
    '构造屏障，核实右侧体积 Dirichlet 约束、光滑零延拓、残差与比较原理。'],
  'N3-t3-11@1': [
    'The first-moment load correction cancels the affine Taylor term at the left boundary.',
    'Prove moment integrability from the kernel, bound the remainder and enforce the boundary data.',
    '一阶矩载荷修正抵消左端 Taylor 展开的线性项。',
    '从核条件推出可积性，估计余项并验证边界数据。'],
  'S12-T2.1@1': [
    'For λ ≥ μ the dilation term preserves a lower bound supplied by bond energy.',
    'Build the energy space and prove the uniform bond inequality and inner product laws.',
    'λ ≥ μ 时膨胀项保持键能给出的下界。',
    '构造能量空间，证明统一键能界与内积性质。'],
  'S12-T4.1@1': [
    'Transfer a Galerkin energy bound by symbol comparison and a duality estimate.',
    'Prove the comparison and uniform norm equivalences for the specified RK grid.',
    '由符号比较与对偶估计，将 Galerkin 能量下界传给配点法。',
    '验证指定 RK 网格的符号比较与统一范数等价。'],
  'S12-T4.8@1': [
    'Stability and interpolation transfer an O(h²) defect to the reconstructed solution.',
    'Establish stability and both approximation estimates with the required smooth extension.',
    '利用稳定性和插值界，将二阶残差界传给重构解。',
    '在光滑延拓条件下证明稳定性和两项逼近估计。'],
  'S12-T4.10@1': [
    'Separate grid and model errors to obtain O(h² + δ²) without fixing their ratio.',
    'Verify the RK operator, uniform stability, smooth extension and load consistency.',
    '拆分网格与模型误差，得到不固定比例的 O(h² + δ²) 界。',
    '核对 RK 算子并证明统一稳定性、光滑延拓与载荷相容性。'],
  'S12-T5.1@1': [
    'One active non-resonant node makes the directional symbol positive at a given frequency.',
    'Verify the node family and its moments. Pointwise positivity still needs a uniform lower bound.',
    '一个投影非零且不共振的节点可保证指定频率的方向符号为正。',
    '核对节点族与矩条件，从逐频正性推进到一致下界。'],
  'S12-T5.6@1': [
    'For fixed δ = M h the quasi-discrete estimate gives a quadratic rate with an explicit M factor.',
    'Establish stability and the defect bound for the given quadrature, extension and loads.',
    '固定 δ = M h，得到显含比例因子的准离散二阶界。',
    '验证指定求积、延拓与载荷下的稳定性和残差界。']
};
