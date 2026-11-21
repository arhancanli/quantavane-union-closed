# Round 16 idea (FLOAT test): exact split F(x,y) = xy - x l(1-y) - y l(1-x) + qL phi(x)phi(y) - g(xy), l(u) = -u log u,
# g(u) = u + (1-u) log(1-u) = sum_{k>=2} u^k/(k(k-1)). Independent copies: E g(XX') = sum_k m_k^2/(k(k-1)) <= s sum_k m_{2k-1}/(k(k-1))
# (Cauchy-Schwarz, (E X^k)^2 <= E X * E X^(2k-1)) = s E[g(X^2)/X]. Hence EF >= qL t^2 + s E kappa(X), kappa(x) = x - 2 l(1-x) - g(x^2)/x,
# with EQUALITY for every law on {0, y}.
from lib16 import *
from scipy.special import xlogy
def ell(u): return -xlogy(u, u)
def g(u): return u + xlogy(1 - u, 1 - u)
def gam(x): return np.where(x > 0, g(x * x) / np.where(x > 0, x, 1), 0.0)
def kap(x): return x - 2 * ell(1 - x) - gam(x)
if __name__ == '__main__':
  rng = np.random.default_rng(0); worst = np.inf
  X, Y = np.meshgrid(np.linspace(0, 1, 301), np.linspace(0, 1, 301))
  split = X * Y - X * ell(1 - Y) - Y * ell(1 - X) + q * L * phi(X) * phi(Y) - g(X * Y)
  print("max |F - split| on grid:", np.abs(F(X, Y) - split).max())
  for trial in range(20000):
      k = rng.integers(1, 6); x = rng.random(k); x[rng.random(k) < .3] = 0; w = rng.random(k); w /= w.sum()
      s = w @ x; t = w @ phi(x); EF = w @ F(x[:, None], x[None, :]) @ w; lo = q * L * t * t + s * (w @ kap(x))
      worst = min(worst, EF - lo)
  print("min over 20000 random laws of EF - (qL t^2 + s E kappa):", worst)
  for y in [0.6, 0.65, 0.6621, 0.69]:
      for pi in [0.9, 0.93, 1.0]:
          x = np.array([0.0, y]); w = np.array([1 - pi, pi]); s = w @ x; t = w @ phi(x)
          EF = w @ F(x[:, None], x[None, :]) @ w; lo = q * L * t * t + s * (w @ kap(x))
          ker = max(2 * t * (a_ * (w @ vfun(x) ** 2) + k_ * (w @ R(x))) for a_, k_ in PAIRS)
          print(f"{{0,{y}}} pi={pi}: EF={EF:.6e} CS bound={lo:.6e} kernels={ker:.6e}")

# Round 16, second form (FLOAT check): F(x,y) = qL phi(x)phi(y) - sum_{k>=2} c_k (x - x^k)(y - y^k), c_k = 1/(k(k-1)); hence
# EF = qL t^2 - sum_k c_k (s - m_k)^2 and, by Cauchy-Schwarz with weight phi (phi > 0 on (0,1), x - x^k = 0 at x = 0, 1),
# sum_k c_k (s - m_k)^2 <= t E omega(X), omega(x) = [x^2 - 2 x g(x) + g(x^2)] / phi(x): EF >= t (qL t - E omega(X)), EXACT on {0, y, 1}.
def omega(x):
    x = np.asarray(x, float); num = x * x - 2 * x * g(x) + g(x * x); ph = phi(x)
    return np.where(ph > 0, num / np.where(ph > 0, ph, 1), 0.0)
if __name__ == '__main__':
    X, Y = np.meshgrid(np.linspace(0, 1, 201), np.linspace(0, 1, 201))
    ser = sum((X - X ** k) * (Y - Y ** k) / (k * (k - 1)) for k in range(2, 4000))
    print("max |F - (qL phi phi - series)| on grid (series to k=4000):", np.abs(F(X, Y) - (q * L * phi(X) * phi(Y) - ser)).max())
    rng = np.random.default_rng(1); worst = np.inf; worst_old = np.inf
    for trial in range(20000):
        k = rng.integers(1, 6); x = rng.random(k); x[rng.random(k) < .2] = 0; x[rng.random(k) < .2] = 1; w = rng.random(k); w /= w.sum()
        t = w @ phi(x); EF = w @ F(x[:, None], x[None, :]) @ w; lo = t * (q * L * t - w @ omega(x)); worst = min(worst, EF - lo)
    print("min over 20000 random laws of EF - t (qL t - E omega):", worst)
    for y in [0.6, 0.6538, 0.69]:
        for d1 in [0.0, 4e-4]:
            x = np.array([0.0, y, 1.0]); w = np.array([0.07, 0.93 - d1, d1]); t = w @ phi(x)
            EF = w @ F(x[:, None], x[None, :]) @ w; lo = t * (q * L * t - w @ omega(x))
            print(f"{{0,{y},1}} mass at 1 {d1}: EF={EF:.6e} omega bound={lo:.6e}")
