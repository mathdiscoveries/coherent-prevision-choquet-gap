"""Page-1 figure: the exact finite-space bound and the pure-event 1/e law.

The script computes state counts as integers and gaps as exact fractions
before converting the gaps to floats for plotting. Both horizontal guides
use the floating-point value math.exp(-1) for 1/e.
Writes hero.png (6.51 in x 1.60 in at 300 DPI) next to this script.
"""

# Standard Library
import math
import os
from fractions import Fraction as Fr

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({'font.size': 8, 'font.family': 'serif',
                     'mathtext.fontset': 'cm'})


def a_r(r):
    return Fr(r, r + 1)**(r + 1)


def states(r):
    return 2 + sum((r + 1)**j for j in range(1, r + 1))


def main():
    inv_e = math.exp(-1)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.51, 1.60))
    ks = list(range(2, 16))
    vals = [float(a_r(k - 2)) for k in ks]
    ax1.axhline(inv_e, color='0.45', lw=0.8, ls='--')
    ax1.text(15.4, inv_e - 0.04, r'$1/e$', ha='right', va='top')
    ax1.plot(ks, vals, 'o-', color='#1f4e79', ms=3, lw=1)
    ax1.set_xlabel(r'number of values $k$ of $f$ (attained with $n=k$)',
                   labelpad=1)
    ax1.set_ylabel(r'largest $\underline{P}f-C$', labelpad=1)
    ax1.set_ylim(-0.02, 0.42)
    ax1.set_xlim(1.5, 15.5)
    ax1.set_title(r'exact bound $((k-2)/(k-1))^{k-1}<1/e$',
                  fontsize=8, pad=3)

    rs = list(range(1, 6))
    xs = [1, 2, 3] + [states(r) for r in rs]
    ys = [0, 0, 0] + [float(a_r(r)) for r in rs]
    ax2.axhline(inv_e, color='0.45', lw=0.8, ls='--')
    ax2.text(1.1, inv_e + 0.012, r'$1/e$', va='bottom')
    ax2.semilogx(xs[:3], ys[:3], 's', color='#b03a2e', ms=3.5,
                 label=r'exact maximum $0$ for $n\leq 3$')
    ax2.semilogx(xs[3:], ys[3:], 'o-', color='#b03a2e', ms=3, lw=1,
                 label=r'witnesses $a_r$ at $N_r$')
    ax2.legend(loc='lower right', fontsize=6.5, frameon=False,
               handlelength=1.6, borderaxespad=0.2)
    for r in rs[:3]:
        x = a_r(r)
        ax2.annotate(f'${x.numerator}/{x.denominator}$',
                     (states(r), float(x)), xytext=(3, -10),
                     textcoords='offset points')
    ax2.set_xlabel(r'number of states $n$ (log scale)', labelpad=1)
    ax2.set_ylabel(r'pure-event $\underline{E}-C$', labelpad=1)
    ax2.set_ylim(-0.03, 0.45)
    ax2.set_title(r'zero for $n\leq 3$; '
                  r'witnesses $a_r=(r/(r+1))^{r+1}\to 1/e$',
                  fontsize=8, pad=3)
    for ax in (ax1, ax2):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)
    fig.subplots_adjust(left=0.065, right=0.99, bottom=0.26, top=0.86,
                        wspace=0.25)
    fig.savefig(os.path.join(HERE, 'hero.png'), dpi=300)


if __name__ == '__main__':
    main()
