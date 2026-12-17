import Desingularization.FunctorialResolution.SmoothPairIndependence.CoactionStableIdeals
import Desingularization.FunctorialResolution.FormalTubes.KaehlerLocalization.FittingIdeals
import Desingularization.FunctorialResolution.FormalTubes.CotangentAnnihilatorLocalization.AwayExponent
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes

noncomputable section

section

variable {B L : Type*} [CommRing B] [CommRing L] [Algebra B L] (M : Submonoid B) [IsLocalization M L]

include M in
theorem map_annihilator_localization (I : Ideal B) (hI : I.FG) :
    Ideal.map (algebraMap B L) (Submodule.annihilator I) = Submodule.annihilator (Ideal.map (algebraMap B L) I) := by
  obtain ⟨s, rfl⟩ := hI
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, Ideal.map_span, Submodule.mem_annihilator_span]
    rintro ⟨_, x, hx, rfl⟩
    have hbx : b • x = 0 := (Submodule.mem_annihilator_span _ _).mp hb ⟨x, hx⟩
    rw [smul_eq_mul] at hbx ⊢
    rw [← map_mul, hbx, map_zero]
  · intro y hy
    rw [Ideal.map_span, Submodule.mem_annihilator_span] at hy
    obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    dsimp only at hy ⊢
    have key : ∀ x ∈ s, ∃ c : M, (c : B) * (b * x) = 0 := by
      intro x hx
      have h := hy ⟨algebraMap B L x, x, hx, rfl⟩
      rw [smul_eq_mul] at h
      have h2 : algebraMap B L (b * x) = 0 := by
        rw [map_mul, ← IsLocalization.mk'_spec L b m, mul_right_comm, h, zero_mul]
      exact (IsLocalization.map_eq_zero_iff M L _).mp h2
    classical
    let c' : B → M := fun x => if hx : x ∈ s then (key x hx).choose else 1
    have hc' : ∀ x ∈ s, (c' x : B) * (b * x) = 0 := by
      intro x hx
      simp only [c', dif_pos hx]
      exact (key x hx).choose_spec
    let C : M := ∏ x ∈ s, c' x
    have hCb : (C : B) * b ∈ Submodule.annihilator (Ideal.span (↑s : Set B)) := by
      rw [Submodule.mem_annihilator_span]
      rintro ⟨x, hx⟩
      rw [smul_eq_mul]
      obtain ⟨D, hD⟩ : (c' x : B) ∣ (C : B) := by
        rw [Submonoid.coe_finsetProd]
        exact Finset.dvd_prod_of_mem _ hx
      rw [hD]
      calc (c' x : B) * D * b * x = D * ((c' x : B) * (b * x)) := by ring
        _ = 0 := by rw [hc' x hx, mul_zero]
    have hy' : IsLocalization.mk' L b m = algebraMap B L ((C : B) * b) * IsLocalization.mk' L (1 : B) (C * m) := by
      rw [← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_eq_iff_eq]
      congr 1
      push_cast
      ring
    rw [hy']
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hCb)

omit [IsLocalization M L] in
theorem map_fittingShape_of_map_inf (t : B) (F : ℕ → Ideal B) (F' : ℕ → Ideal L) (l : ℕ)
    (hinf : ∀ D, Ideal.map (algebraMap B L) (Submodule.annihilator (F (D + l)) ⊓ F (D + 1 + l)) =
      Submodule.annihilator (F' (D + l)) ⊓ F' (D + 1 + l)) (hl : F' l = Ideal.map (algebraMap B L) (F l)) :
    Ideal.map (algebraMap B L) (Ideal.span {t} * (F l ⊔ ⨆ D : ℕ, (Submodule.annihilator (F (D + l)) ⊓ F (D + 1 + l)))) =
      Ideal.span {algebraMap B L t} * (F' l ⊔ ⨆ D : ℕ, (Submodule.annihilator (F' (D + l)) ⊓ F' (D + 1 + l))) := by
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_sup, Ideal.map_iSup, hl]
  simp_rw [hinf]

include M in
theorem map_fittingShape_away [IsNoetherianRing B] (t : B) (F : ℕ → Ideal B) (F' : ℕ → Ideal L)
    (hF : ∀ j, F' j = Ideal.map (algebraMap B L) (F j)) (l : ℕ) :
    Ideal.map (algebraMap B L) (Ideal.span {t} * (F l ⊔ ⨆ D : ℕ, (Submodule.annihilator (F (D + l)) ⊓ F (D + 1 + l)))) =
      Ideal.span {algebraMap B L t} * (F' l ⊔ ⨆ D : ℕ, (Submodule.annihilator (F' (D + l)) ⊓ F' (D + 1 + l))) := by
  refine map_fittingShape_of_map_inf t F F' l (fun D => ?_) (hF l)
  rw [IsLocalization.map_inf M L, map_annihilator_localization M _ (IsNoetherian.noetherian _), hF, hF]

end

section

variable (k : Type u) [Field k]

def fittingIdealOver {S : Type u} [CommRing S] [Algebra k S] (t : S) (j : ℕ) : Ideal S :=
  letI := polynomialAlgebraOf (k := k) t
  fittingIdeal S (KaehlerDifferential k[X] S) j

theorem fittingIdealOver_localization {B L : Type u} [CommRing B] [CommRing L] [Algebra k B] [Algebra k L] [Algebra B L]
    [IsScalarTower k B L] (b : B) [IsLocalization.Away b L] (T : B)
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] B) (j : ℕ) :
    fittingIdealOver k (algebraMap B L T) j = Ideal.map (algebraMap B L) (fittingIdealOver k T j) := by
  letI := polynomialAlgebraOf (k := k) T
  letI := polynomialAlgebraOf (k := k) (algebraMap B L T)
  haveI := CotangentAnnihilatorLocalization.isScalarTower_polynomial (k := k) (B := B) (L := L) T
  haveI : Algebra.FiniteType k[X] B := hfg
  exact KaehlerLocalization.fittingIdeal_kaehler_map (R := k[X]) b j

def fittingShapeOver {S : Type u} [CommRing S] [Algebra k S] (t : S) (l : ℕ) : Ideal S :=
  Ideal.span {t} * (fittingIdealOver k t l ⊔ ⨆ D : ℕ, (Submodule.annihilator (fittingIdealOver k t (D + l)) ⊓ fittingIdealOver k t (D + 1 + l)))

theorem fittingShapeOver_localization {B L : Type u} [CommRing B] [CommRing L] [Algebra k B] [Algebra k L] [Algebra B L]
    [IsScalarTower k B L] (b : B) [IsLocalization.Away b L] (T : B)
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] B) (l : ℕ) :
    Ideal.map (algebraMap B L) (fittingShapeOver k T l) = fittingShapeOver k (algebraMap B L T) l := by
  haveI : IsNoetherianRing B := by
    letI := polynomialAlgebraOf (k := k) T
    haveI : Algebra.FiniteType k[X] B := hfg
    exact Algebra.FiniteType.isNoetherianRing k[X] B
  exact map_fittingShape_away (Submonoid.powers b) T (fun j => fittingIdealOver k T j)
    (fun j => fittingIdealOver k (algebraMap B L T) j) (fun j => fittingIdealOver_localization k b T hfg j) l

end

section

attribute [-instance] Subalgebra.isScalarTower_left

variable (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

abbrev chartAlgebra (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Algebra k (Q.Chart h₁ h₂) :=
  ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra

theorem blowupCenterIdealShift_eq_fittingShape (Q : BigradedData A K) (l : ℕ) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    blowupCenterIdealShift k Q l h₁ h₂ = (letI := chartAlgebra k Q h₁ h₂; fittingShapeOver k (Q.chartParameter h₁ h₂) l) := rfl

lemma finiteType_chart [Algebra.FiniteType k A] (Q : BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    letI := chartAlgebra k Q h₁ h₂
    letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    Algebra.FiniteType k[X] (Q.Chart h₁ h₂) := by
  letI := chartAlgebra k Q h₁ h₂
  haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
  haveI : Algebra.FiniteType A (Q.Chart h₁ h₂) := inferInstance
  haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) :=
    IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.aeval_C _ x).symm)
  exact Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _

end

section

attribute [-instance] Subalgebra.isScalarTower_left

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
variable {m₁ m₁' m₂ m₂' : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₁' : m₁' ∈ Q.piece (0, 0 + 1))
  (h₂ : m₂ ∈ Q.piece (0 + 1, 0)) (h₂' : m₂' ∈ Q.piece (0, 0 + 1))

lemma coe_el_eq_single {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    ((Q.generator hx : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = AddMonoidAlgebra.single ν x := rfl

lemma el_mul_swap : Q.generator (Q.piece_step 0 0 h₁') * Q.generator h₁ * (Q.generator h₂ * Q.generator h₂') =
    Q.generator (Q.piece_step 0 0 h₂') * Q.generator h₂ * (Q.generator h₁ * Q.generator h₁') := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, coe_el_eq_single, AddMonoidAlgebra.single_mul_single]
  congr 1
  ring

abbrev OverlapChart : Type u := Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₂ h₂') (Q.generator h₁ * Q.generator h₁'))

lemma isUnit_transition_denominator : IsUnit (algebraMap Q.bigradedAlgebra (OverlapChart Q h₁ h₁' h₂ h₂') (Q.generator h₁ * Q.generator h₁')) := by
  rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂')]
  exact IsLocalization.Away.algebraMap_isUnit _

def chartTransition : Q.Chart h₁ h₁' →+* OverlapChart Q h₁ h₁' h₂ h₂' :=
  IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₁') (isUnit_transition_denominator Q h₁ h₁' h₂ h₂')

lemma chartTransition_algebraMap (s : Q.bigradedAlgebra) : chartTransition Q h₁ h₁' h₂ h₂' (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₁') s) =
    algebraMap Q.bigradedAlgebra (OverlapChart Q h₁ h₁' h₂ h₂') s := by
  exact IsLocalization.lift_eq _ _

lemma chartTransition_invSelf : chartTransition Q h₁ h₁' h₂ h₂' (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₁')) *
    algebraMap Q.bigradedAlgebra (OverlapChart Q h₁ h₁' h₂ h₂') (Q.generator h₁ * Q.generator h₁') = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₁') (Q.generator h₁ * Q.generator h₁')
  rw [← chartTransition_algebraMap, ← map_mul (chartTransition Q h₁ h₁' h₂ h₂')]
  exact (congrArg (chartTransition Q h₁ h₁' h₂ h₂') ((mul_comm _ _).trans h)).trans (map_one _)

lemma invSelf_mul_overlap : algebraMap (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂') (IsLocalization.Away.invSelf (Q.generator h₂ * Q.generator h₂')) *
    algebraMap Q.bigradedAlgebra (OverlapChart Q h₁ h₁' h₂ h₂') (Q.generator h₂ * Q.generator h₂') = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := Q.Chart h₂ h₂') (Q.generator h₂ * Q.generator h₂')
  rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂'),
    ← map_mul (algebraMap (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂'))]
  exact (congrArg (algebraMap (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂')) ((mul_comm _ _).trans h)).trans (map_one _)

omit [Algebra A K] in
private theorem mul_inverse_eq_of_cross {L : Type u} [CommRing L] (a₁ a₂ E₁ E₂ u₁ u₂ : L) (hsw : a₁ * E₂ = a₂ * E₁)
    (hΛ : u₁ * E₁ = 1) (hI : u₂ * E₂ = 1) : a₁ * u₁ = a₂ * u₂ := by
  linear_combination (u₁ * u₂) * hsw - (a₁ * u₁) * hI + (a₂ * u₂) * hΛ

lemma chartTransition_chartParameter : chartTransition Q h₁ h₁' h₂ h₂' (Q.chartParameter h₁ h₁') =
    algebraMap (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂') (Q.chartParameter h₂ h₂') := by
  unfold BigradedData.chartParameter
  rw [map_mul (chartTransition Q h₁ h₁' h₂ h₂'), chartTransition_algebraMap,
    map_mul (algebraMap (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂')),
    ← IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂')]
  refine mul_inverse_eq_of_cross _ _ _ _ _ _ ?_ (chartTransition_invSelf Q h₁ h₁' h₂ h₂') (invSelf_mul_overlap Q h₁ h₁' h₂ h₂')
  rw [← map_mul (algebraMap Q.bigradedAlgebra (OverlapChart Q h₁ h₁' h₂ h₂')),
    ← map_mul (algebraMap Q.bigradedAlgebra (OverlapChart Q h₁ h₁' h₂ h₂')), el_mul_swap]

variable (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A]

private theorem map_fittingShapeOver_of_localizations {R C₁ C₂ O : Type u} [CommRing R] [CommRing C₁] [CommRing C₂]
    [CommRing O] [Algebra R C₁] [Algebra R C₂] [Algebra R O] [Algebra C₂ O] [IsScalarTower R C₂ O]
    [Algebra k C₁] [Algebra k C₂] [Algebra k O] [IsScalarTower k C₂ O]
    (x y : R) [IsLocalization.Away x C₁] [IsLocalization.Away y C₂] [IsLocalization.Away (algebraMap R C₂ x) O]
    (φ : C₁ →+* O) (hφ : ∀ r, φ (algebraMap R C₁ r) = algebraMap R O r)
    (hk : ∀ a : k, φ (algebraMap k C₁ a) = algebraMap k O a)
    (t₁ : C₁) (t₂ : C₂) (ht : φ t₁ = algebraMap C₂ O t₂)
    (hfg₁ : letI := polynomialAlgebraOf (k := k) t₁; Algebra.FiniteType k[X] C₁)
    (hfg₂ : letI := polynomialAlgebraOf (k := k) t₂; Algebra.FiniteType k[X] C₂) (l : ℕ) :
    Ideal.map φ (fittingShapeOver k t₁ l) = Ideal.map (algebraMap C₂ O) (fittingShapeOver k t₂ l) := by
  letI : Algebra C₁ O := φ.toAlgebra
  haveI : IsScalarTower R C₁ O := IsScalarTower.of_algebraMap_eq (fun r => (hφ r).symm)
  haveI : IsScalarTower k C₁ O := IsScalarTower.of_algebraMap_eq (fun a => (hk a).symm)
  haveI : IsLocalization.Away (algebraMap R C₁ y) O := IsLocalization.Away.commutes C₁ C₂ O x y
  have e1 := fittingShapeOver_localization k (B := C₁) (L := O) (algebraMap R C₁ y) t₁ hfg₁ l
  have e2 := fittingShapeOver_localization k (B := C₂) (L := O) (algebraMap R C₂ x) t₂ hfg₂ l
  calc Ideal.map φ (fittingShapeOver k t₁ l) = fittingShapeOver k (φ t₁) l := e1
    _ = fittingShapeOver k (algebraMap C₂ O t₂) l := by rw [ht]
    _ = _ := e2.symm

theorem map_blowupCenterIdealShift_overlap (hFG : Q.bigradedAlgebra.FG) (l : ℕ) :
    Ideal.map (chartTransition Q h₁ h₁' h₂ h₂') (blowupCenterIdealShift k Q l h₁ h₁') =
      Ideal.map (algebraMap (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂')) (blowupCenterIdealShift k Q l h₂ h₂') := by
  letI := chartAlgebra k Q h₁ h₁'
  letI := chartAlgebra k Q h₂ h₂'
  have hk : ∀ a : k, chartTransition Q h₁ h₁' h₂ h₂' (algebraMap k (Q.Chart h₁ h₁') a) =
      algebraMap k (OverlapChart Q h₁ h₁' h₂ h₂') a := by
    intro a
    rw [IsScalarTower.algebraMap_apply k (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂')]
    show chartTransition Q h₁ h₁' h₂ h₂' (algebraMap A (Q.Chart h₁ h₁') (algebraMap k A a)) =
      algebraMap (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂') (algebraMap A (Q.Chart h₂ h₂') (algebraMap k A a))
    rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₁'), chartTransition_algebraMap,
      IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₂ h₂'),
      ← IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₂ h₂') (OverlapChart Q h₁ h₁' h₂ h₂')]
  exact map_fittingShapeOver_of_localizations k (Q.generator h₁ * Q.generator h₁') (Q.generator h₂ * Q.generator h₂')
    (chartTransition Q h₁ h₁' h₂ h₂') (chartTransition_algebraMap Q h₁ h₁' h₂ h₂') hk
    (Q.chartParameter h₁ h₁') (Q.chartParameter h₂ h₂') (chartTransition_chartParameter Q h₁ h₁' h₂ h₂')
    (finiteType_chart k Q hFG h₁ h₁') (finiteType_chart k Q hFG h₂ h₂') l

end

section

attribute [-instance] Subalgebra.isScalarTower_left

variable (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

def blowupCenterSetShift (Q : BigradedData A K) (l : ℕ) (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) : Set K :=
  {z | ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)), z = x * Ring.inverse (algebraMap A K (c * c')) ^ j ∧
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∈
      blowupCenterIdealShift k Q l hc hc'}

theorem blowupCenterSetShift_zero (Q : BigradedData A K) (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) : blowupCenterSetShift k Q 0 c c' hc hc' = normalizedChartSet k Q c c' hc hc' := rfl

lemma mul_mem_reesDegree_one_one (Q : BigradedData A K) {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) : algebraMap A K (c * c') ∈ Q.piece (1, 1) := by
  rw [map_mul]
  simpa using Q.mul_mem_piece _ _ _ _ hc hc'

lemma pow_mem_reesDegree (Q : BigradedData A K) {y : K} (hy : y ∈ Q.piece (1, 1)) (n : ℕ) : y ^ n ∈ Q.piece (n, n) := by
  induction n with
  | zero => rw [pow_zero]; exact Q.one_mem_piece
  | succ n ih => rw [pow_succ]; exact Q.mul_mem_piece _ _ _ _ ih hy

variable [Algebra.FiniteType k A] [IsLocalization (nonZeroDivisors A) K]

omit [Algebra k A] [Algebra.FiniteType k A] [IsLocalization (nonZeroDivisors A) K] in
private theorem chart_change_eval {S C₁ C₂ L : Type u} [CommRing S] [CommRing C₁] [CommRing C₂] [CommRing L]
    (σ₁ : S →+* C₁) (σ₂ : S →+* C₂) (ρ : C₂ →+* L) (φ : C₁ →+* L) (x e : S) (i₁ : C₁) (i₂ : C₂) (j : ℕ)
    (hc : ∀ s, φ (σ₁ s) = ρ (σ₂ s)) (hinv : φ i₁ * ρ (σ₂ e) = 1) :
    ρ (σ₂ x * i₂ ^ j) = φ (σ₁ x * i₁ ^ j) * ρ (σ₂ e * i₂) ^ j := by
  have hpow : φ i₁ ^ j * ρ (σ₂ e) ^ j = 1 := by rw [← mul_pow, hinv, one_pow]
  simp only [map_mul, map_pow, hc, mul_pow]
  linear_combination (-(ρ (σ₂ x) * ρ i₂ ^ j)) * hpow

set_option maxHeartbeats 1600000 in
theorem blowupCenterSetShift_subset_span (Q : BigradedData A K) (hFG : Q.bigradedAlgebra.FG) (l : ℕ) {c₁ c₁' c₂ c₂' : A}
    (hc₁ : algebraMap A K c₁ ∈ Q.piece (0 + 1, 0)) (hc₁' : algebraMap A K c₁' ∈ Q.piece (0, 0 + 1))
    (hc₂ : algebraMap A K c₂ ∈ Q.piece (0 + 1, 0)) (hc₂' : algebraMap A K c₂' ∈ Q.piece (0, 0 + 1))
    (hn₁ : c₁ * c₁' ∈ nonZeroDivisors A) (hn₂ : c₂ * c₂' ∈ nonZeroDivisors A) (S : Subalgebra A K)
    (hS : diagonalFractionSet Q c₁ c₁' ⊆ S) :
    blowupCenterSetShift k Q l c₁ c₁' hc₁ hc₁' ⊆ Submodule.span S (blowupCenterSetShift k Q l c₂ c₂' hc₂ hc₂') := by
  rintro z ⟨j, x, hx, rfl, hw⟩
  have hmem : (chartTransition Q hc₁ hc₁' hc₂ hc₂') (algebraMap Q.bigradedAlgebra (Q.Chart hc₁ hc₁') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁') ^ j) ∈ Ideal.map (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (blowupCenterIdealShift k Q l hc₂ hc₂') := by
    rw [← map_blowupCenterIdealShift_overlap Q hc₁ hc₁' hc₂ hc₂' k hFG l]
    exact Ideal.mem_map_of_mem _ hw
  obtain ⟨⟨⟨s, hsI⟩, ⟨_, a, rfl⟩⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')))
    (OverlapChart Q hc₁ hc₁' hc₂ hc₂')).mp hmem
  dsimp only at hs
  rw [map_pow (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂'))] at hs
  have f1 : (chartTransition Q hc₁ hc₁' hc₂ hc₂') (algebraMap Q.bigradedAlgebra (Q.Chart hc₁ hc₁') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁') ^ j) = algebraMap Q.bigradedAlgebra (OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hx) * (chartTransition Q hc₁ hc₁' hc₂ hc₂') (IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁')) ^ j := by
    rw [map_mul (chartTransition Q hc₁ hc₁' hc₂ hc₂'), map_pow (chartTransition Q hc₁ hc₁' hc₂ hc₂'), chartTransition_algebraMap]
  have f2 : algebraMap Q.bigradedAlgebra (OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hx) = (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx)) :=
    IsScalarTower.algebraMap_apply _ _ _ _
  have hu : (chartTransition Q hc₁ hc₁' hc₂ hc₂') (IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁')) * (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) = 1 := by
    have h0 := chartTransition_invSelf Q hc₁ hc₁' hc₂ hc₂'
    rwa [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')] at h0
  have hφ : (chartTransition Q hc₁ hc₁' hc₂ hc₂') (algebraMap Q.bigradedAlgebra (Q.Chart hc₁ hc₁') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁') ^ j) * (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) ^ (a + j) = (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx)) * (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) ^ a := by
    rw [f1, f2]
    calc _ = (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx)) * (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) ^ a * ((chartTransition Q hc₁ hc₁' hc₂ hc₂') (IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁')) * (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁'))) ^ j := by ring
      _ = _ := by rw [hu, one_pow, mul_one]
  have hι : (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) ((algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx)) * (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) ^ a) = (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (s * (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) ^ j) := by
    rw [map_mul (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')), map_mul (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')), map_pow (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')), map_pow (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂'))]
    linear_combination (-1 : OverlapChart Q hc₁ hc₁' hc₂ hc₂') * hφ + (algebraMap (Q.Chart hc₂ hc₂') (OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) ^ j * hs
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')))
    (S := OverlapChart Q hc₁ hc₁' hc₂ hc₂') hι
  dsimp only at hN
  have hy : x * algebraMap A K (c₁ * c₁') ^ (N + a) ∈ Q.piece (j + (N + a), j + (N + a)) :=
    Q.mul_mem_piece _ _ _ _ hx (pow_mem_reesDegree Q (mul_mem_reesDegree_one_one Q hc₁ hc₁') (N + a))
  have hgen : Q.generator hy = Q.generator hx * (Q.generator hc₁ * Q.generator hc₁') ^ (N + a) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_el_eq_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_pow]
    congr 1
    · ext <;> simp <;> ring
    · rw [map_mul]
  have hw' : algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hy) *
      IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂') ^ (j + (N + a)) ∈
      blowupCenterIdealShift k Q l hc₂ hc₂' := by
    apply Ideal.mul_mem_right
    have h' : algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hy) = (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) ^ N * (s * (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) ^ j) := by
      rw [hgen, map_mul (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂')),
        map_pow (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂'))]
      linear_combination hN
    rw [h']
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hsI)
  have hσ : x * algebraMap A K (c₁ * c₁') ^ (N + a) * Ring.inverse (algebraMap A K (c₂ * c₂')) ^ (j + (N + a)) ∈
      blowupCenterSetShift k Q l c₂ c₂' hc₂ hc₂' := by
    unfold blowupCenterSetShift
    exact ⟨j + (N + a), _, hy, rfl, hw'⟩
  have hq : algebraMap A K (c₂ * c₂') * Ring.inverse (algebraMap A K (c₁ * c₁')) ∈ S := by
    apply hS
    unfold diagonalFractionSet
    exact ⟨1, _, mul_mem_reesDegree_one_one Q hc₂ hc₂', by rw [pow_one]⟩
  have hqn := S.pow_mem hq (j + (N + a))
  obtain ⟨U₁, hU₁⟩ := IsLocalization.map_units K (⟨c₁ * c₁', hn₁⟩ : nonZeroDivisors A)
  obtain ⟨U₂, hU₂⟩ := IsLocalization.map_units K (⟨c₂ * c₂', hn₂⟩ : nonZeroDivisors A)
  have hU₁' : (U₁ : K) = algebraMap A K (c₁ * c₁') := hU₁
  have hU₂' : (U₂ : K) = algebraMap A K (c₂ * c₂') := hU₂
  have key : x * Ring.inverse (algebraMap A K (c₁ * c₁')) ^ j =
      (algebraMap A K (c₂ * c₂') * Ring.inverse (algebraMap A K (c₁ * c₁'))) ^ (j + (N + a)) *
        (x * algebraMap A K (c₁ * c₁') ^ (N + a) * Ring.inverse (algebraMap A K (c₂ * c₂')) ^ (j + (N + a))) := by
    rw [← hU₁', ← hU₂', Ring.inverse_unit, Ring.inverse_unit]
    have e1 : (U₂ : K) ^ (j + (N + a)) * ((U₂⁻¹ : Kˣ) : K) ^ (j + (N + a)) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have e2 : ((U₁⁻¹ : Kˣ) : K) ^ (N + a) * (U₁ : K) ^ (N + a) = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    linear_combination (-(x * ((U₁⁻¹ : Kˣ) : K) ^ j)) * e1 -
      (x * ((U₁⁻¹ : Kˣ) : K) ^ j * ((U₂ : K) ^ (j + (N + a)) * ((U₂⁻¹ : Kˣ) : K) ^ (j + (N + a)))) * e2
  rw [key]
  exact Submodule.smul_mem _ (⟨_, hqn⟩ : S) (Submodule.subset_span hσ)

theorem span_blowupCenterSetShift_eq_overlap [IsReduced A] (𝔠 IS : Ideal A) (Q : BigradedData A K) (_hQ : IsReesData Q 𝔠 IS)
    (hFG : Q.bigradedAlgebra.FG) (l : ℕ) {c₁ c₁' c₂ c₂' : A}
    (hc₁ : algebraMap A K c₁ ∈ Q.piece (0 + 1, 0)) (hc₁' : algebraMap A K c₁' ∈ Q.piece (0, 0 + 1))
    (hc₂ : algebraMap A K c₂ ∈ Q.piece (0 + 1, 0)) (hc₂' : algebraMap A K c₂' ∈ Q.piece (0, 0 + 1))
    (_h𝔠₁ : c₁ ∈ 𝔠) (_h𝔠₁' : c₁' ∈ 𝔠 * IS) (_h𝔠₂ : c₂ ∈ 𝔠) (_h𝔠₂' : c₂' ∈ 𝔠 * IS)
    (hn₁ : c₁ * c₁' ∈ nonZeroDivisors A) (hn₂ : c₂ * c₂' ∈ nonZeroDivisors A) :
    Submodule.span (Algebra.adjoin A (diagonalFractionSet Q c₁ c₁' ∪ diagonalFractionSet Q c₂ c₂')) (blowupCenterSetShift k Q l c₁ c₁' hc₁ hc₁') =
      Submodule.span (Algebra.adjoin A (diagonalFractionSet Q c₁ c₁' ∪ diagonalFractionSet Q c₂ c₂')) (blowupCenterSetShift k Q l c₂ c₂' hc₂ hc₂') := by
  have hS₁ : diagonalFractionSet Q c₁ c₁' ⊆ Algebra.adjoin A (diagonalFractionSet Q c₁ c₁' ∪ diagonalFractionSet Q c₂ c₂') :=
    fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hS₂ : diagonalFractionSet Q c₂ c₂' ⊆ Algebra.adjoin A (diagonalFractionSet Q c₁ c₁' ∪ diagonalFractionSet Q c₂ c₂') :=
    fun z hz => Algebra.subset_adjoin (Or.inr hz)
  apply le_antisymm
  · exact Submodule.span_le.mpr (blowupCenterSetShift_subset_span k Q hFG l hc₁ hc₁' hc₂ hc₂' hn₁ hn₂ _ hS₁)
  · exact Submodule.span_le.mpr (blowupCenterSetShift_subset_span k Q hFG l hc₂ hc₂' hc₁ hc₁' hn₂ hn₁ _ hS₂)

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
