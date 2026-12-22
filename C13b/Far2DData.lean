/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.CertChecker

@[expose] public section

namespace C13b

def farTreeB3 : Far2DTree :=
  (.split false (.split true (.split false (.split true (.split false (.split true (.leaf .belowMin []) (.split false (.leaf .belowMin []) (.split true (.leaf .belowMin []) (.split false (.leaf .aboveWedge []) (.split true (.leaf .belowMin []) (.leaf .aboveWedge [])))))) (.split true (.split false (.leaf .belowMin []) (.split true (.leaf .belowMin []) (.split false (.leaf .belowMin []) (.split true (.split false (.leaf .belowMin []) (.split true (.leaf .belowMin []) (.leaf .wit [513,171484,49889,112896,12521,242472]))) (.leaf .wit [513,179668,49893,104712,16609,240432]))))) (.split false (.split true (.leaf .belowMin []) (.split false (.leaf .wit [513,224672,41725,74000,37049,228180]) (.leaf .wit [513,224664,49913,61728,41137,240460]))) (.split true (.split false (.split true (.split false (.leaf .belowMin []) (.leaf .wit [513,191940,47853,96520,22741,238392])) (.leaf .wit [513,204212,49905,82196,28873,240448])) (.leaf .wit [513,198072,56041,82200,26829,246584])) (.leaf .wit [513,228744,64245,37184,47269,260932]))))) (.split false (.leaf .aboveWedge []) (.leaf .wit [133121,523100,1884]))) (.split true (.split false (.split true (.split false (.split true (.split false (.split true (.leaf .wit [513,144892,53969,135412,2301,246548]) (.leaf .wit [513,157164,53973,123132,6389,246556])) (.leaf .wit [513,146932,60109,125184,4345,254736])) (.leaf .wit [513,169432,60121,102672,16609,254752])) (.leaf .wit [513,153060,72393,104728,10477,269068])) (.split false (.leaf .wit [513,214416,76517,35148,43181,275248]) (.leaf .wit [150237,523044,1828]))) (.leaf .wit [513,181668,105157,29036,35005,316164])) (.leaf .wit [142061,523064,1848]))) (.leaf .wit [141313,523120,1904])) (.leaf .wit [160457,523020,1804]))

def farTreeB5 : Far2DTree :=
  (.split false (.split true (.split false (.split true (.split false (.split true (.leaf .belowMin []) (.leaf .aboveWedge [])) (.split true (.split false (.leaf .belowMin []) (.split true (.leaf .belowMin []) (.split false (.leaf .belowMin []) (.split true (.split false (.leaf .belowMin []) (.leaf .wit [283650,522784,1568])) (.split false (.split true (.leaf .belowMin []) (.split false (.leaf .belowMin []) (.leaf .wit [295938,522804,1588]))) (.leaf .wit [293890,522800,1584])))))) (.split false (.split true (.leaf .belowMin []) (.leaf .aboveWedge [])) (.split true (.split false (.split true (.split false (.leaf .belowMin []) (.split true (.leaf .belowMin []) (.split false (.leaf .belowMin []) (.split true (.leaf .belowMin []) (.leaf .wit [3074,63184,234650,66128,514,398152]))))) (.split false (.leaf .aboveWedge []) (.leaf .wit [1026,75456,240806,49760,10734,402256]))) (.split true (.split false (.split true (.split false (.split true (.leaf .belowMin []) (.leaf .wit [13314,46816,236678,82496,514,398136])) (.leaf .wit [21506,34540,242806,88640,514,404268])) (.leaf .wit [9218,52952,238734,74312,514,400188])) (.leaf .wit [23554,28400,248942,90688,514,408356])) (.leaf .wit [1026,61132,244886,57948,514,408384]))) (.leaf .aboveWedge []))))) (.leaf .aboveWedge [])) (.split true (.leaf .wit [291842,522796,1580]) (.leaf .wit [320658,523072,1856]))) (.leaf .aboveWedge [])) (.split true (.leaf .wit [306178,522820,1604]) (.leaf .wit [326758,14822,523040,1824])))

def farTreeB7 : Far2DTree :=
  (.split false (.split false (.split true (.split false (.split true (.leaf .belowMin []) (.leaf .aboveWedge [])) (.split true (.split false (.leaf .belowMin []) (.split true (.split false (.leaf .belowMin []) (.split true (.split false (.leaf .belowMin []) (.leaf .wit [447899,522840,1624])) (.split false (.leaf .belowMin []) (.leaf .wit [425415,522864,1648])))) (.split false (.split true (.leaf .belowMin []) (.split false (.leaf .belowMin []) (.leaf .wit [396803,522900,1684]))) (.leaf .wit [402931,522892,1676])))) (.leaf .aboveWedge []))) (.leaf .aboveWedge [])) (.split true (.leaf .wit [413151,522876,1660]) (.leaf .aboveWedge []))) (.leaf .wit [419283,522872,1656]))

end C13b
