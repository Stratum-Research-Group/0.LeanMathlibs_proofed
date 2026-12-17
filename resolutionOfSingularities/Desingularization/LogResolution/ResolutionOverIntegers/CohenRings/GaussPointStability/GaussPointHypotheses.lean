import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

structure GaussPointAssumptions (k : Type u) [CommRing k] [IsLocalRing k] : Prop where
  toPt : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t
  ptf : ValuativePointProperties k
  base : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k
  nv : NormalizedBlowupIsVariety k
  sm : BaseIsModel k
  refl : OpenMoveRefl k
  xeq : SpaceEquivariant k
  gaussEx : ExistsGaussPoint k
  gaussModel : GaussPointEqSupOpenMovesOnModel k
  gaussHom : GaussPointHomogeneousSummandLe k
  gaussGen : ExistsClosedMoveOverGaussPoint k
  indep : SupOpenMovesIndepOfUntilt k
  pist : BoundaryIdealStable k

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

structure StandingHypotheses [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] (red : k →+* κ) {e : ℕ} (s : Fin e → k) (φ : k →+* k)
    {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} (V : PerfectCompleteValuation p O) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') : Prop where
  wb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ
  ac : MonicPolynomialsHaveRoots V
  cy : UntiltFieldIsValued V
  unc : Cardinal.mk k < Cardinal.mk (ResClasses V)
  b : IsBase F₀.toEquivariantBoundaryVariety (some N)
  big : TubeCoveredByUntiltPoints V t X'.F

theorem isNormalVariety_of_isBlowupModel [IsLocalRing k] (H : GaussPointAssumptions k) {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {W : PointSpace k K'} (hW : F.IsBlowupModel W) :
    IsNormalVariety W := by
  obtain ⟨J, hJ, rfl⟩ := hW
  exact (H.nv K' j F F.X J F.var F.inv hJ.1 hJ.2.1).1

theorem isMove_closed_of_isMove_open {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'} {P Q : UntiltPoint V k K' t}
    (h : IsMove (some N) X' P Q true) : IsMove (some N) X' P Q false := by
  obtain ⟨hP, hQ, ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩, hv⟩ := h
  refine ⟨hP, hQ, ⟨c, j, j', τ, τ', h1, h2, h3, ?_⟩, fun i => ?_⟩
  · simp only [↓reduceIte, Bool.false_eq_true] at h4 ⊢
    exact h4.le
  · obtain ⟨vb, c', h5, h6, h7⟩ := hv i
    refine ⟨vb, c', h5, h6, ?_⟩
    simp only [↓reduceIte, Bool.false_eq_true] at h7 ⊢
    have := V.v.map_add_eq_of_lt_right (x := c' - 1) (y := 1) (by rw [map_one]; exact h7)
    rwa [sub_add_cancel, map_one] at this

theorem isCenter_and_seminorm_monomial_eq_of_isMove [IsLocalRing k] (H : GaussPointAssumptions k) (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {N? : Option ℕ} {l : ℕ}
    {X' : FrameOverBase F₀ l K'} {W U : PointSpace k K'} (hW : IsNormalVariety W) (hUW : U ⊆ W) (hE : IsEquivariant V t N? X' U)
    {P : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) (t := t) X'.F U) {R : Subalgebra k K'} (hR : R ∈ U) (hc : IsCenter P R)
    {Q : UntiltPoint V k K' t} (hQ : IsMove N? X' P Q true) :
    IsCenter Q R ∧ ∀ m ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R, Q.seminorm m = P.seminorm m := by
  obtain ⟨R', hR', ⟨hcP, hcQ, -⟩, hm⟩ := hE.2 P hP Q hQ
  obtain ⟨w, hw⟩ := H.toPt m t K' p O V hCy P
  have : R' = R := H.ptf.cen_uniq hW (hUW hR') (hUW hR) ((isCenter_iff_isCenteredAt hw).1 hcP) ((isCenter_iff_isCenteredAt hw).1 hc)
  subst this
  exact ⟨hcQ, hm⟩

section
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ} {s : Fin e → k} {φ : k →+* k}
variable {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}

theorem StandingHypotheses.isMove_refl [IsLocalRing k] (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') : ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X, IsMove (some N) X' P P true :=
  H.refl K K' p O V κ red e m s t φ C.wb C.ac C.cy F₀ N l X' C.b C.big

theorem StandingHypotheses.isEquivariant_space [IsLocalRing k] (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') : IsEquivariant V t (some N) X' X'.F.X :=
  H.xeq K K' p O V κ red e m s t φ C.wb C.ac C.cy F₀ N l X' C.b C.big

theorem StandingHypotheses.isStableOn_boundaryIdeal [IsLocalRing k] (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') : IsStableOn V t (some N) X' X'.F.X X'.F.X X'.F.π :=
  H.pist K K' p O V κ red e m s t φ C.wb C.ac C.cy F₀ N l X' C.b C.big

theorem supOpenMoves_le_one [IsLocalRing k] (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') {W U : PointSpace k K'} (hW : IsNormalVariety W) (hUW : U ⊆ W)
    (hE : IsEquivariant V t (some N) X' U) {P : UntiltPoint V k K' t} (hPX : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    (hP : P ∈ untiltTube (V := V) (t := t) X'.F U) {R : Subalgebra k K'} (hR : R ∈ U) (hc : IsCenter P R) {f : K'}
    (hf : f ∈ R) : supOpenMoves V N X' P f ≤ 1 :=
  csSup_le ⟨P.seminorm f, P, C.isMove_refl H P hPX, rfl⟩ (by
    rintro r ⟨Q, hQ, rfl⟩
    exact ((isCenter_and_seminorm_monomial_eq_of_isMove H C.cy hW hUW hE hP hR hc hQ).1.2 f hf).1)

theorem bddAbove_seminorm_openMoves [IsLocalRing k] (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') {W U : PointSpace k K'} (hW : IsNormalVariety W) (hUW : U ⊆ W)
    (hE : IsEquivariant V t (some N) X' U) {P : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) (t := t) X'.F U)
    {R : Subalgebra k K'} (hR : R ∈ U) (hc : IsCenter P R) {f : K'} (hf : f ∈ R) :
    BddAbove {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q true ∧ r = Q.seminorm f} :=
  ⟨1, by
    rintro r ⟨Q, hQ, rfl⟩
    exact ((isCenter_and_seminorm_monomial_eq_of_isMove H C.cy hW hUW hE hP hR hc hQ).1.2 f hf).1⟩

theorem seminorm_eq_supOpenMoves_on_space [IsLocalRing k] (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') {P : UntiltPoint V k K' t} {g : LocalSeminorm k K'}
    (hg : ∀ (W U : PointSpace k K'), X'.F.IsBlowupModel W → IsOpenSubspace U W → X'.F.G.IsCoveredByHomogeneousCharts U → IsEquivariant V t (some N) X' U →
      ∀ Q, IsMove (some N) X' P Q false → ∀ R ∈ U, IsCenter Q R → ∀ f ∈ R, g.v f = supOpenMoves V N X' Q f) :
    ∀ Q, IsMove (some N) X' P Q false → ∀ R ∈ X'.F.X, IsCenter Q R → ∀ f ∈ R, g.v f = supOpenMoves V N X' Q f :=
  hg X'.F.X X'.F.X (H.sm K' l X'.F) (isOpenSubspace_self X'.F.var) X'.F.inv (C.isEquivariant_space H)

theorem exists_gauss_seminorm_of_mem_untiltTube [IsLocalRing k] (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') {P : UntiltPoint V k K' t} (hPX : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X) :
    ∃ g : LocalSeminorm k K', g.R = ⊤ ∧
    (∀ (W U : PointSpace k K'), X'.F.IsBlowupModel W → IsOpenSubspace U W → X'.F.G.IsCoveredByHomogeneousCharts U → IsEquivariant V t (some N) X' U →
      ∀ Q, IsMove (some N) X' P Q false → ∀ R ∈ U, IsCenter Q R → ∀ f ∈ R, g.v f = supOpenMoves V N X' Q f) ∧
    (∀ (s : Finset (Fin l → ℤ)) (f : (Fin l → ℤ) → K'), (∀ d ∈ s, f d ∈ X'.F.G.pc d) →
      ∀ d ∈ s, g.v (f d) ≤ g.v (∑ d' ∈ s, f d')) ∧
    ∃ Q, IsMove (some N) X' P Q false ∧ Q.LiesOver g := by
  obtain ⟨g, hg⟩ := H.gaussEx K K' p O V κ red e m s t φ C.wb C.ac C.cy C.unc F₀ N l X' C.b C.big P hPX
  exact ⟨g, hg.1, H.gaussModel K K' p O V κ red e m s t φ C.wb C.ac C.cy F₀ N l X' C.b C.big P hPX g hg,
    H.gaussHom K K' p O V κ red e m s t φ C.wb C.ac C.cy F₀ N l X' C.b C.big P hPX g hg,
    H.gaussGen K K' p O V κ red e m s t φ C.wb C.ac C.cy C.unc F₀ N l X' C.b C.big P hPX g hg⟩
end
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
