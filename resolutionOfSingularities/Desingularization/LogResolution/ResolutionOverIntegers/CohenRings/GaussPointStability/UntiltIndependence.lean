import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousSummandBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MoveIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSupIndependence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence (eq_of_max_pow_eq sSup_max_const)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem seminorm_nonneg (P : UntiltPoint V k K t) (f : K) : 0 ≤ P.seminorm f := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

theorem untiltIdealNorm_nonneg (W : PointSpace k K) (J : IdealSheaf k K) (P : UntiltPoint V k K t) : 0 ≤ untiltIdealNorm W J P :=
  Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact seminorm_nonneg P f)
end

structure IndependenceHypotheses (k : Type u) [CommRing k] [IsLocalRing k] : Prop where
  ptf : ValuativePointProperties k
  refl : GaussPoint.OpenMoveRefl k
  xeq : GaussPoint.SpaceEquivariant k
  pist : GaussPoint.BoundaryIdealStable k
  gstAt : ClosedOpenMoves.StableNormEqClosedMoveSup k
  gstOpen : ClosedOpenMoves.ClosedMoveSupEqOpenMoveSup k
  homIdl : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence.ExistsAdmissibleIdealNormEqMaxHomogeneous k
  supHom : SupOpenMovesHomogeneousSummandLe k

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

structure StandingHypotheses [IsLocalRing k] (V : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] (red : k →+* κ) {e mt : ℕ} (s : Fin e → k)
    (t : Fin mt → k) (φ : k →+* k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') : Prop where
  hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ
  ac : MonicPolynomialsHaveRoots V
  cy : UntiltFieldIsValued V
  b : IsBase F₀.toEquivariantBoundaryVariety (some N)
  big : TubeCoveredByUntiltPoints V t X'.F

variable [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ} {s : Fin e → k} {φ : k →+* k}
variable {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}

theorem supOpenMoves_nonneg (P : UntiltPoint V k K' t) (x : K') : 0 ≤ GaussPoint.supOpenMoves V N X' P x := by
  unfold GaussPoint.supOpenMoves
  exact Real.sSup_nonneg (by rintro t ⟨Q, -, rfl⟩; exact seminorm_nonneg Q x)

theorem isCenter_of_openMove (H : IndependenceHypotheses k) (C : StandingHypotheses V red s t φ F₀ N X') {P : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    {R : Subalgebra k K'} (hR : R ∈ X'.F.X) (hc : IsCenter P R) {Q : UntiltPoint V k K' t}
    (hQ : IsMove (some N) X' P Q true) : IsCenter Q R := by
  obtain ⟨R', hR', ⟨hcP, hcQ, -⟩, -⟩ :=
    (H.xeq K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big).2 P hP Q hQ
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V C.cy P
  have : R' = R := H.ptf.cen_uniq X'.F.var hR' hR ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hcP) ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc)
  exact this ▸ hcQ

theorem supIdealNormOnMoves_eq_max (H : IndependenceHypotheses k) (C : StandingHypotheses V red s t φ F₀ N X') {P : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    {R : Subalgebra k K'} (hR : R ∈ X'.F.X) (hc : IsCenter P R) {x : K'} (hx : x ∈ R) {J : IdealSheaf k K'} {m : ℕ}
    (hJ : ∀ w : LocalSeminorm k K', w.IsCentredAt R → idealNorm X'.F.X J w = max (w.v x) (idealNorm X'.F.X X'.F.π w ^ m)) :
    ClosedOpenMoves.supIdealNormOnMoves V N X' J P true = max (GaussPoint.supOpenMoves V N X' P x) (untiltIdealNorm X'.F.X X'.F.π P ^ m) := by
  have hPi := H.pist K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big
  have key : ∀ Q, IsMove (some N) X' P Q true →
      untiltIdealNorm X'.F.X J Q = max (Q.seminorm x) (untiltIdealNorm X'.F.X X'.F.π P ^ m) := by
    intro Q hQ
    obtain ⟨wQ, hwQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V C.cy Q
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hwQ, hJ wQ ((GaussPoint.isCenter_iff_isCenteredAt hwQ).1 (isCenter_of_openMove H C hP hR hc hQ)),
      ← GaussPoint.untiltIdealNorm_eq_idealNorm hwQ X'.F.X X'.F.π, hPi.2.2.2 P hP Q hQ, hwQ.2 x]
  have hset : {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q true ∧ r = untiltIdealNorm X'.F.X J Q} =
      {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q true ∧ r = max (Q.seminorm x) (untiltIdealNorm X'.F.X X'.F.π P ^ m)} := by
    ext r
    constructor
    · rintro ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ, key Q hQ⟩
    · rintro ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ, (key Q hQ).symm⟩
  unfold ClosedOpenMoves.supIdealNormOnMoves GaussPoint.supOpenMoves
  rw [hset]
  exact sSup_max_const (ι := UntiltPoint V k K' t) (P := fun Q => IsMove (some N) X' P Q true) (F := fun Q => Q.seminorm x)
    ⟨P, H.refl K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big P hP⟩
    ⟨1, by rintro t ⟨Q, hQ, rfl⟩; exact ((isCenter_of_openMove H C hP hR hc hQ).2 x hx).1⟩

theorem supOpenMoves_eq_of_mem_piece (H : IndependenceHypotheses k) (C : StandingHypotheses V red s t φ F₀ N X') {P P' : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    (hP' : P' ∈ untiltTube (V := V) (t := t) X'.F X'.F.X) (hRR : P.R = P'.R) (hv : ∀ f, P.seminorm f = P'.seminorm f)
    {R : Subalgebra k K'} (hR : R ∈ X'.F.X) (hc : IsCenter P R) {x : K'} (hx : x ∈ R)
    (hhom : ∃ d, x ∈ X'.F.G.pc d) : GaussPoint.supOpenMoves V N X' P x = GaussPoint.supOpenMoves V N X' P' x := by
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V C.cy P
  have hw' : P'.LiesOver w := ⟨hw.1.trans hRR, fun f => (hw.2 f).trans (hv f)⟩
  have hc' : IsCenter P' R := (GaussPoint.isCenter_iff_isCenteredAt hw').2 ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc)
  have hcc : untiltIdealNorm X'.F.X X'.F.π P' = untiltIdealNorm X'.F.X X'.F.π P :=
    (GaussPoint.untiltIdealNorm_eq_idealNorm hw' _ _).trans (GaussPoint.untiltIdealNorm_eq_idealNorm hw _ _).symm
  have hwz : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := GaussPoint.mem_boundaryTube_of_mem_untiltTube hw hP
  refine eq_of_max_pow_eq (supOpenMoves_nonneg P x) (supOpenMoves_nonneg P' x) (untiltIdealNorm_nonneg _ _ P) hP.2.2.2 ?_
  intro m hm
  obtain ⟨J, hJQ, hJ⟩ := H.homIdl K' l X'.F R hR x hx hhom m hm
  rw [← supIdealNormOnMoves_eq_max H C hP hR hc hx hJ, ← hcc, ← supIdealNormOnMoves_eq_max H C hP' hR hc' hx hJ,
    ← H.gstOpen K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big J hJQ P hP,
    ← H.gstOpen K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big J hJQ P' hP',
    ← H.gstAt K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big J hJQ w hwz P hw,
    ← H.gstAt K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big J hJQ w hwz P' hw']
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
variable [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ} {s : Fin e → k} {φ : k →+* k}
variable {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}

theorem seminorm_le_supOpenMoves (H : IndependenceHypotheses k) (C : StandingHypotheses V red s t φ F₀ N X') {P : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    {R : Subalgebra k K'} (hR : R ∈ X'.F.X) (hc : IsCenter P R) {y : K'} (hy : y ∈ R) {Q : UntiltPoint V k K' t}
    (hQ : IsMove (some N) X' P Q true) : Q.seminorm y ≤ GaussPoint.supOpenMoves V N X' P y :=
  le_csSup ⟨1, by rintro t ⟨Q', hQ', rfl⟩; exact ((isCenter_of_openMove H C hP hR hc hQ').2 y hy).1⟩ ⟨Q, hQ, rfl⟩

theorem supOpenMoves_eq_of_mul_isUnitIn (H : IndependenceHypotheses k) (C : StandingHypotheses V red s t φ F₀ N X') {P : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    {R : Subalgebra k K'} (hR : R ∈ X'.F.X) (hc : IsCenter P R) {f a b : K'} (hf : f ∈ R) (hbU : IsUnitIn R b)
    (hfab : f * b = a) : GaussPoint.supOpenMoves V N X' P f = GaussPoint.supOpenMoves V N X' P a := by
  have key : ∀ Q, IsMove (some N) X' P Q true → Q.seminorm f = Q.seminorm a := by
    intro Q hQ
    obtain ⟨wQ, hwQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V C.cy Q
    have hcQ := isCenter_of_openMove H C hP hR hc hQ
    have hb1 : Q.seminorm b = 1 :=
      le_antisymm (hcQ.2 b hbU.1).1 (not_lt.1 fun h => ((hcQ.2 b hbU.1).2.1 h) hbU)
    have hfR : f ∈ wQ.R := by rw [hwQ.1]; exact hcQ.1 hf
    have hbR : b ∈ wQ.R := by rw [hwQ.1]; exact hcQ.1 hbU.1
    have hm := wQ.mul f hfR b hbR
    rw [hfab] at hm
    simp only [hwQ.2, hb1, mul_one] at hm
    exact hm.symm
  unfold GaussPoint.supOpenMoves
  congr 1
  ext t
  constructor
  · rintro ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ, key Q hQ⟩
  · rintro ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ, (key Q hQ).symm⟩

theorem seminorm_sum_le (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K' t) {ι : Type*} (S : Finset ι) (f : ι → K')
    (hs : ∀ d ∈ S, f d ∈ Q.R) {r : ℝ} (ht : 0 ≤ r) (h : ∀ d ∈ S, Q.seminorm (f d) ≤ r) : Q.seminorm (∑ d ∈ S, f d) ≤ r := by
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy Q
  have hs' : ∀ d ∈ S, f d ∈ w.R := fun d hd => by rw [hw.1]; exact hs d hd
  have h' : ∀ d ∈ S, w.v (f d) ≤ r := fun d hd => by rw [hw.2]; exact h d hd
  have h0 : w.v 0 = 0 := (w.supp 0 (zero_mem _)).2 (fun hu => hu.2.1 rfl)
  have := Finset.sum_induction f (fun y => y ∈ w.R ∧ w.v y ≤ r)
    (fun a b ha hb => ⟨add_mem ha.1 hb.1, (w.add a ha.1 b hb.1).trans (max_le ha.2 hb.2)⟩)
    ⟨zero_mem _, by rw [h0]; exact ht⟩ (fun d hd => ⟨hs' d hd, h' d hd⟩)
  rw [← hw.2]; exact this.2

theorem supOpenMoves_sum_le (H : IndependenceHypotheses k) (C : StandingHypotheses V red s t φ F₀ N X') {P P' : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    (hP' : P' ∈ untiltTube (V := V) (t := t) X'.F X'.F.X) {R : Subalgebra k K'} (hR : R ∈ X'.F.X) (hc : IsCenter P R)
    (hc' : IsCenter P' R) (S : Finset (Fin l → ℤ)) (f : (Fin l → ℤ) → K') (hf : ∀ d ∈ S, f d ∈ R ∧ f d ∈ X'.F.G.pc d)
    (heq : ∀ d ∈ S, GaussPoint.supOpenMoves V N X' P (f d) = GaussPoint.supOpenMoves V N X' P' (f d)) :
    GaussPoint.supOpenMoves V N X' P (∑ d ∈ S, f d) ≤ GaussPoint.supOpenMoves V N X' P' (∑ d ∈ S, f d) := by
  unfold GaussPoint.supOpenMoves
  apply csSup_le (show ({r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q true ∧ r = Q.seminorm (∑ d ∈ S, f d)} : Set ℝ).Nonempty
    from ⟨_, P, H.refl K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big P hP, rfl⟩)
  rintro r ⟨Q, hQ, rfl⟩
  refine seminorm_sum_le C.cy Q S f (fun d hd => (isCenter_of_openMove H C hP hR hc hQ).1 (hf d hd).1)
    (supOpenMoves_nonneg P' _) (fun d hd => ?_)
  calc Q.seminorm (f d) ≤ GaussPoint.supOpenMoves V N X' P (f d) := seminorm_le_supOpenMoves H C hP hR hc (hf d hd).1 hQ
    _ = GaussPoint.supOpenMoves V N X' P' (f d) := heq d hd
    _ ≤ GaussPoint.supOpenMoves V N X' P' (∑ d ∈ S, f d) :=
      H.supHom K K' p O V κ red e mt s t φ C.hW C.ac C.cy F₀ N l X' C.b C.big P' hP' R hR hc' S f hf d hd

theorem supOpenMoves_eq_of_isHomogeneous_chart (H : IndependenceHypotheses k) (C : StandingHypotheses V red s t φ F₀ N X') {P P' : UntiltPoint V k K' t}
    (hP : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X) (hP' : P' ∈ untiltTube (V := V) (t := t) X'.F X'.F.X) (hRR : P.R = P'.R)
    (hv : ∀ f, P.seminorm f = P'.seminorm f) {A : Subalgebra k K'} (hAinv : X'.F.G.IsHomogeneous A) {q : Ideal A}
    (hR : localizationAt A q ∈ X'.F.X) (hc : IsCenter P (localizationAt A q)) (y : K') (hy : y ∈ A) :
    GaussPoint.supOpenMoves V N X' P y = GaussPoint.supOpenMoves V N X' P' y := by
  obtain ⟨fs, hfs, hsum⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ y).1 (hAinv (show y ∈ Subalgebra.toSubmodule A from hy))
  have hy' : y = ∑ d ∈ fs.support, fs d := by rw [← hsum]; rfl
  have hf : ∀ d ∈ fs.support, fs d ∈ localizationAt A q ∧ fs d ∈ X'.F.G.pc d := fun d _ =>
    ⟨le_localizationAt A q (Submodule.mem_inf.1 (hfs d)).2, (Submodule.mem_inf.1 (hfs d)).1⟩
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V C.cy P
  have hw' : P'.LiesOver w := ⟨hw.1.trans hRR, fun f => (hw.2 f).trans (hv f)⟩
  have hc' : IsCenter P' (localizationAt A q) := (GaussPoint.isCenter_iff_isCenteredAt hw').2 ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc)
  have heq : ∀ d ∈ fs.support, GaussPoint.supOpenMoves V N X' P (fs d) = GaussPoint.supOpenMoves V N X' P' (fs d) := fun d hd =>
    supOpenMoves_eq_of_mem_piece H C hP hP' hRR hv hR hc (hf d hd).1 ⟨d, (hf d hd).2⟩
  rw [hy']
  exact le_antisymm (supOpenMoves_sum_le H C hP hP' hR hc hc' fs.support fs hf heq)
    (supOpenMoves_sum_le H C hP' hP hR hc' hc fs.support fs hf fun d hd => (heq d hd).symm)
end

theorem supOpenMovesIndepOfUntilt (k : Type u) [CommRing k] [IsLocalRing k] (H : IndependenceHypotheses k) : GaussPoint.SupOpenMovesIndepOfUntilt k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hac hcy F₀ N l X' hb hbig P hP P' hP' hRR hv R hR hc f hf
  have C : StandingHypotheses V red s t φ F₀ N X' := ⟨hW, hac, hcy, hb, hbig⟩
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hcy P
  have hw' : P'.LiesOver w := ⟨hw.1.trans hRR, fun f => (hw.2 f).trans (hv f)⟩
  have hc' : IsCenter P' R := (GaussPoint.isCenter_iff_isCenteredAt hw').2 ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc)
  obtain ⟨A, -, hAinv, ⟨q, hq, rfl⟩, -⟩ := X'.F.inv R hR
  obtain ⟨a, b, hbq, rfl⟩ := (PointLocalization.mem_localizationAt_iff hq).1 hf
  have hfab : (a : K') / b * b = a := div_mul_cancel₀ _ (PointLocalization.coe_ne_zero_of_not_mem hbq)
  rw [supOpenMoves_eq_of_mul_isUnitIn H C hP hR hc hf (PointLocalization.isUnitIn_localizationAt_of_not_mem hbq) hfab,
    supOpenMoves_eq_of_mul_isUnitIn H C hP' hR hc' hf (PointLocalization.isUnitIn_localizationAt_of_not_mem hbq) hfab]
  exact supOpenMoves_eq_of_isHomogeneous_chart H C hP hP' hRR hv hAinv hR hc a a.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSupIndependence
