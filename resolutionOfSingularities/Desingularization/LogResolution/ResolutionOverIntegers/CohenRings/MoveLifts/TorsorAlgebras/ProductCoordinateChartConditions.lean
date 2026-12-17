import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltAffineRingCoordinates
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ProductCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem rows_mem_component {m N1 nB : ℕ} (L : Fin m → LinkedChart TD ek F₀ N X' V) (hn : ∀ a, (L a).tauData.cB.n = nB)
    (eβ : (Σ a : Fin m, Fin (L a).tauData.cB.n) ≃ Fin N1)
    (r : ∀ a' a, Matrix (Fin (L a').tauData.cB.n) (Fin (L a).tauData.cB.n) (L a').doubleChart.D.Rb) (M'' : ℕ)
    (hr : ∀ a' a w, ((L a).doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc w → ∀ i k, (r a' a i k : TD.Kb) ∈ TD.T.Fb.G.pc (M'' • w))
    (wa : Fin m → Fin (l + TD.r) → ℤ) (hwa : ∀ a, ((L a).doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc (wa a))
    (bix0 : Fin nB → Fin N1) (G : ∀ a, Matrix (Fin N1) (Fin N1) (L a).doubleChart.D.Rb)
    (hG2 : ∀ a c b', G a (bix0 c) b' = r a (eβ.symm b').1 (Fin.cast (hn a).symm c) (eβ.symm b').2)
    (hG3 : ∀ a b, b ∉ Set.range bix0 → ∃ b₀, ∀ b', G a b b' = if b' = b₀ then 1 else 0) (a : Fin m) :
    (∀ b, ∃ w, ∀ b', (G a b b' : TD.Kb) ∈ TD.T.Fb.G.pc (w - -(M'' • wa (eβ.symm b').1))) ∧
    (∀ c b', (G a (bix0 (Fin.cast (hn a) c)) b' : TD.Kb) ∈ TD.T.Fb.G.pc (- -(M'' • wa (eβ.symm b').1))) := by
  have h0 : ∀ c b', (G a (bix0 c) b' : TD.Kb) ∈ TD.T.Fb.G.pc (M'' • wa (eβ.symm b').1) := fun c b' => by
    rw [hG2]; exact hr _ _ _ (hwa _) _ _
  refine ⟨fun b => ?_, fun c b' => by rw [neg_neg]; exact h0 _ _⟩
  by_cases hb : b ∈ Set.range bix0
  · obtain ⟨c, rfl⟩ := hb
    exact ⟨0, fun b' => by rw [zero_sub, neg_neg]; exact h0 _ _⟩
  · obtain ⟨b₀, hb₀⟩ := hG3 a b hb
    refine ⟨-(M'' • wa (eβ.symm b₀).1), fun b' => ?_⟩
    rw [hb₀ b']
    split_ifs with h
    · subst h; rw [sub_self]; simpa using TD.T.Fb.G.one
    · simp

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]
  (L : LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
  (wβ : Fin N1 → Fin (l + TD.r) → ℤ)

theorem evalAt_mem_component (GY : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY (l + TD.r)) (hFG : ∀ w (f : TD.Kb), f ∈ TD.T.Fb.G.pc w → ib f ∈ GY.pc w)
    (hFβ : ∀ b, β b ∈ GY.pc (wβ b)) (w : Fin (l + TD.r) → ℤ) (P : MvPolynomial (Fin N1) L.doubleChart.D.Rb)
    (hP : L.HasWeight wβ w P) : L.evalAt ib β P ∈ GY.pc w :=
  aeval_map_mem_component GY _ β wβ hFβ w P fun d hd => by
    obtain ⟨w', h1, h2⟩ := hP d hd
    exact ⟨w', hFG _ _ h1, h2⟩

variable {G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb} {bx : Fin L.tauData.cB.n → Fin N1} {τ : ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n}

theorem exists_baseCoord_mem_component (pk : ProductChartData L ib β wβ G bx τ) (GY : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY (l + TD.r))
    (hFG : ∀ w (f : TD.Kb), f ∈ TD.T.Fb.G.pc w → ib f ∈ GY.pc w) (hFβ : ∀ b, β b ∈ GY.pc (wβ b))
    (hind : AlgebraicIndependent ib.fieldRange β) (i : Fin L.doubleChart.zc.n) : ∃ w, (pk.θB i : KY) ∈ GY.pc w := by
  obtain ⟨w, k, P, hP, heq⟩ := pk.θBwt i
  have hH := evalAt_mem_component L ib β wβ GY hFG hFβ 0 pk.H pk.Hwt
  have hne : L.evalAt ib β pk.H ≠ 0 := aeval_map_ne_zero_of_algebraicIndependent ib β _ hind _ pk.Hne
  have hθ : (pk.θB i : KY) = L.evalAt ib β P * ((L.evalAt ib β pk.H)⁻¹) ^ k := by
    rw [← heq, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), mul_one]
  have h2 := pow_mem_component GY (GY.inv _ _ hH) k
  refine ⟨w, ?_⟩
  have h3 := GY.mul _ _ _ _ (evalAt_mem_component L ib β wβ GY hFG hFβ w P hP) h2
  rw [hθ]; simpa using h3

theorem exists_productCoord_mem_component (GY : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY (l + TD.r))
    (hFG : ∀ w (f : TD.Kb), f ∈ TD.T.Fb.G.pc w → ib f ∈ GY.pc w) (hFβ : ∀ b, β b ∈ GY.pc (wβ b))
    (hφ : ∀ k, ∃ g, L.doubleChart.unitCoord k ∈ TD.T.Fb.G.pc g) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb)
    (hrow : ∀ b, ∃ w, ∀ b', (G b b' : TD.Kb) ∈ TD.T.Fb.G.pc (w - wβ b')) (j : Fin (L.doubleChart.P.e + N1)) :
    ∃ w, L.productCoord ib β G j ∈ GY.pc w := by
  refine Fin.addCases (fun k => ?_) (fun b => ?_) j
  · obtain ⟨g, hg⟩ := hφ k
    exact ⟨g, by simpa [LinkedChart.productCoord] using hFG _ _ hg⟩
  · obtain ⟨w, hw⟩ := hrow b
    refine ⟨w, ?_⟩
    simp only [LinkedChart.productCoord, Fin.append_right]
    refine Submodule.sum_mem _ fun b' _ => ?_
    have := GY.mul _ _ _ _ (hFG _ _ (hw b')) (hFβ b')
    simpa using this

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]
  {L : LinkedChart TD ek F₀ N X' V} {ib : TD.Kb →ₐ[kb] KY} {N1 : ℕ} {β : Fin N1 → KY}
  {wβ : Fin N1 → Fin (l + TD.r) → ℤ} {G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb} {bx : Fin L.tauData.cB.n → Fin N1}
  {τ : ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n} (pk : ProductChartData L ib β wβ G bx τ)

theorem map_tiltCoord_mem (hX : ∀ a, L.doubleChart.tiltCoord a = TD.tiltCoord a) (k : Fin TD.r) : ib (TD.tiltCoord k) ∈ pk.A := pk.hRb ⟨_, coord_mem_tiltAffineRing L.doubleChart hX k⟩

theorem chartUniformizer_eq_prod_pow (hX : ∀ a, L.doubleChart.tiltCoord a = TD.tiltCoord a) : pk.πA = ∏ k, (⟨ib (TD.tiltCoord k), map_tiltCoord_mem pk hX k⟩ : pk.A) ^ TD.α k := by
  apply Subtype.ext
  change _ = pk.A.val _
  rw [pk.hπA, coe_tiltUniformizer_eq_prod_pow L.doubleChart, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow]; rfl

theorem isUnit_map_tiltCoord_of_not_mem (hX : ∀ a, L.doubleChart.tiltCoord a = TD.tiltCoord a) (k : Fin TD.r) (hk : k ∉ L.doubleChart.P.I) : IsUnit (⟨ib (TD.tiltCoord k), map_tiltCoord_mem pk hX k⟩ : pk.A) := by
  obtain ⟨y, hy⟩ := (isUnit_coord_of_not_mem L.doubleChart hX k hk).exists_right_inv
  refine IsUnit.of_mul_eq_one (b := (⟨ib (y : TD.Kb), pk.hRb y⟩ : pk.A)) (Subtype.ext ?_)
  have := congrArg (fun z : L.doubleChart.D.Rb => ib (z : TD.Kb)) hy
  simpa [← map_mul] using this

theorem var_mem (b : Fin N1) : β b ∈ pk.A := by
  rw [pk.A_eq]
  exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_range_self b)))

theorem prime_or_isUnit_map_tiltCoord_of_mem_spec (hTiltCoordPrimeOrUnit : TiltCoordPrimeOrUnitOnProductChart Vp Λ kb) (hind : AlgebraicIndependent ib.fieldRange β) :
    ∀ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec pk.A, ∀ k, ∃ h : ib (TD.tiltCoord k) ∈ R, Prime (⟨_, h⟩ : R) ∨ IsUnit (⟨_, h⟩ : R) := by
  rw [pk.A_eq]
  exact hTiltCoordPrimeOrUnit red t FV TD ek L.doubleChart KY ib N1 β _ hind (aeval_map_ne_zero_of_algebraicIndependent ib β _ hind _ pk.Hne) (aeval_map_mem_adjoin ib β _ _)

theorem satisfiesChartConditions_of_tiltCoord_eq (hX : ∀ a, L.doubleChart.tiltCoord a = TD.tiltCoord a) (hPte : LiftTransferOfMonomialChart Vp Λ kb) (hAC : MonicPolynomialsHaveRoots Vp) (hτ : L.IsDescendedZeroSectionNbhdMap τ)
    (hα : ∀ k (hk : k ∈ L.doubleChart.P.I), L.doubleChart.zc.C.α (L.doubleChart.P.μ ⟨k, hk⟩).1 = TD.α k) :
    L.HasLiftTransfer pk.πA (fun k => ⟨ib (TD.tiltCoord k), map_tiltCoord_mem pk hX k⟩) pk.bY pk.s (pk.sb.comp τ.tau) :=
  hPte red t FV TD ek F₀ N X' V L τ pk.A pk.πA _ pk.bY pk.s pk.sb hAC hτ (chartUniformizer_eq_prod_pow pk hX) (fun k hk => isUnit_map_tiltCoord_of_not_mem pk hX k hk)
    hα pk.sb_s pk.sb_b

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

theorem productCoord_castAdd (L : LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) {e0 : ℕ} (he : L.doubleChart.P.e = e0) (h : L.doubleChart.P.e + N1 = e0 + N1)
    (k : Fin e0) : L.productCoord ib β G (Fin.cast h.symm (Fin.castAdd N1 k)) = ib (L.doubleChart.unitCoord (Fin.cast he.symm k)) := by
  have : Fin.cast h.symm (Fin.castAdd N1 k) = Fin.castAdd N1 (Fin.cast he.symm k) := Fin.ext rfl
  rw [this]; simp [LinkedChart.productCoord]

theorem productCoord_natAdd (L : LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) {e0 : ℕ} (he : L.doubleChart.P.e = e0) (h : L.doubleChart.P.e + N1 = e0 + N1)
    (b : Fin N1) : L.productCoord ib β G (Fin.cast h.symm (Fin.natAdd e0 b)) = ∑ b', ib (G b b' : TD.Kb) * β b' := by
  have : Fin.cast h.symm (Fin.natAdd e0 b) = Fin.natAdd L.doubleChart.P.e b := Fin.ext (by simp [he])
  rw [this]; simp [LinkedChart.productCoord]

theorem sum_row_mul_eq_sum_sigma {m N1 nB : ℕ} (L : Fin m → LinkedChart TD ek F₀ N X' V) (hn : ∀ a, (L a).tauData.cB.n = nB)
    (eβ : (Σ a : Fin m, Fin (L a).tauData.cB.n) ≃ Fin N1)
    (r : ∀ a' a, Matrix (Fin (L a').tauData.cB.n) (Fin (L a).tauData.cB.n) (L a').doubleChart.D.Rb)
    (bix0 : Fin nB → Fin N1) (G : ∀ a, Matrix (Fin N1) (Fin N1) (L a).doubleChart.D.Rb)
    (hG2 : ∀ a c b', G a (bix0 c) b' = r a (eβ.symm b').1 (Fin.cast (hn a).symm c) (eβ.symm b').2)
    (ib : TD.Kb →ₐ[kb] KY) (β : Fin N1 → KY) (a' : Fin m) (i : Fin (L a').tauData.cB.n) :
    ∑ b', ib (G a' (bix0 (Fin.cast (hn a') i)) b' : TD.Kb) * β b' =
      ∑ a, ∑ c, ib (r a' a i c : TD.Kb) * β (eβ ⟨a, c⟩) := by
  rw [← Equiv.sum_comp eβ, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hG2, eβ.symm_apply_apply]
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ProductCoordinates
