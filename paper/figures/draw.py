"""Draw the rate function from its formula."""
# Standard Library
from math import log2
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def log_star(x):
    k = 0
    while x > 1:
        x, k = log2(x), k + 1
    return k


def rate(x, y, rho):
    """Lambda at T = 2^(2^x) when 1/rho = 2^(2^y), for x > 0 and y > 0."""
    excess = max(0, log_star(x) - log_star(y))
    return min(x, y) + (1 - rho) * excess


INK, GREY = '#191919', '#666666'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 9})
fig, ax = plt.subplots(figsize=(6.6, 2.6), dpi=300)
xs = [i / 200 for i in range(1, 4001)]
ax.plot(xs, xs, color='#257de0', lw=2)
ax.plot(xs, [rate(x, 8, 2.0**-256) for x in xs], color='#f47230', lw=2)
ax.plot(xs, [rate(x, 1, 0.25) for x in xs], color='#00b894', lw=2)
ax.text(14.2, 15.3, r'$\rho=0$', color=INK, ha='right')
ax.text(20.2, 9.0, r'$\rho=2^{-256}$', color=INK, va='center')
ax.text(20.2, 4.0, r'$\rho=1/4$', color=INK, va='center')
ax.plot([8], [8], 'o', ms=8, color='#f47230', mec='white', mew=1.5)
ax.annotate(r'$T=1/\rho$', (8, 8), (8.4, 6.2), color=GREY)
ax.set_xlim(0, 20)
ax.set_ylim(0, 20)
ax.set_xticks(range(0, 21, 4))
ax.set_yticks(range(0, 21, 5))
ax.set_xlabel(r'$\log_2\log_2 T$', color=INK)
ax.set_ylabel(r'rate $\Lambda(T,\rho)$', color=INK)
ax.grid(color='#e6e6e6', lw=0.6)
ax.set_axisbelow(True)
for side in ('top', 'right'):
    ax.spines[side].set_visible(False)
for side in ('left', 'bottom'):
    ax.spines[side].set_color('#b0b0b0')
ax.tick_params(colors=GREY, length=0)
fig.savefig(Path(__file__).with_name('rate.png'), bbox_inches='tight',
            facecolor='white')
