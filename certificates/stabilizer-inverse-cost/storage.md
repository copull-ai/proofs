# Storage for the strict inequality

The alphabet consists of all eight triples of bits and all finite
strings are allowed, including leading zeros and the empty string.
Fix $W=2321$, start at $z=945$, and ask only whether the final state
is less than 945. The eight costs are
$0,256,945,1120,1201,1376,2065,2321$. Write $[x]$ for clipping the
integer $x$ to $[0,W]$.

## Reading in either direction

A letter of cost $k$ sends $z$ to $[2z-k]$. The preimage of a test
$z<h$, where $1\le h\le W$, is the test with threshold
$\lceil(h+k)/2\rceil$. The [finite checker](c99/stream_cert.c)
starts at 945 in each of these two systems and closes the sets
under their eight transitions. Every state $0,\ldots,W$ and every
threshold $1,\ldots,W$ is reached. The count was checked again
by refining the tables obtained from the emitted scalar function.

Two different states are distinguished by a reachable threshold
between them, and two different thresholds by a reachable state.
Thus the exact minima are 2322 for forward reading and 2321 for
reverse reading. Both need 12 bits. There are zero reserved codes
and respectively 1774 and 1775 unused patterns.

## Summarizing a block before knowing the incoming state

A block of length $d$ acts by
$$
      z\longmapsto[H z-q],\qquad H=2^d,\qquad
      q=945a+1120b+256c,\qquad 0\le a,b,c<H.
$$
Here $a$ uses the complemented size digits. This follows by composing
the updates, since both plateaus are preserved. Distinct actions
must be distinguished even with only the final yes-or-no query.
A prefix can supply any incoming state and a suffix can test any
threshold. Conversely, storing the action suffices by composition.

All actions are increasing in the weak sense, fix the two endpoints
and have three possible forms.

* With no interior output there is a jump from zero to $W$, with
  $W$ possible jump positions. For a last zero at $i$, take
  $H=2^{22}$ and $a=b=c=\lceil Hi/W\rceil$. This gives
  $Hi\le q\le H(i+1)-W$ as required.
* With exactly one interior output, the input $i$ and value $v$
  can each range from 1 to $W-1$. Take the same $H$ and set
  $q=Hi-v=Wu+r$ with $0\le r<W$. The checker verifies for every
  such $r$ that $945A+256B=r$ for some $0\le A\le255$ and
  $|B|\le945$. Both $u$ and $H-1-u$ exceed 945 because
  $H-W+1\le q\le H(W-1)-1$. Thus $(a,b,c)=(u+A,u,u+B)$ works.
  Since $H>W$, no other interior output occurs.
* With at least two interior outputs, there are two consecutive
  ones. Their difference recovers $H$ and either value recovers
  $q$. Necessarily $H<W$, so $0\le d\le11$. Starting at $q=0$,
  update the set of attainable offsets by $q\mapsto2q+k$ for
  all eight costs and count each offset once. The first two positive
  values before clipping are $H-(q\bmod H)$ and $2H-(q\bmod H)$.
  Keep exactly those offsets for which the second is below $W$.
  The input for that second value then lies inside the domain since
  $q\le W(H-1)$. Counts by length are recorded in the
  [replay output](receipts/stream.txt). Independently taking the
  three bounded sums by sliding windows gave the same counts.

The three disjoint counts sum to
$2321+2320^2+5072413=10457134$. This requires 24 bits with zero
reserved codes and 6320082 unused patterns. These minima concern
unrestricted digit strings. No reachability claim is made for the
subset coming from actual tensor degenerations.
