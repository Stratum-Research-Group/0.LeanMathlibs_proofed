import Desingularization.FunctorialResolution.SmoothPairIndependence.IdealsUnderFlatMaps
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.SmoothPairIndependence.ChartTransitions
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open TensorProduct

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension AddMonoidAlgebra

noncomputable section

section

lemma map_ringInverse_of_isUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {u : R} (hu : IsUnit u) :
    f (Ring.inverse u) = Ring.inverse (f u) := by
  obtain ⟨v, rfl⟩ := hu
  have hv : f (v : R) = ((Units.map (f : R →* S) v : Sˣ) : S) := rfl
  rw [Ring.inverse_unit, hv, Ring.inverse_unit, Units.coe_map_inv]
  rfl

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

def reesAlgebraEval : Q.bigradedAlgebra →+* K :=
  (AddMonoidAlgebra.lift K K (ℕ × ℕ) (1 : Multiplicative (ℕ × ℕ) →* K)).toRingHom.comp
    (Q.bigradedAlgebra.val : Q.bigradedAlgebra →ₐ[A] AddMonoidAlgebra K (ℕ × ℕ)).toRingHom

lemma reesAlgebraEval_el {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : reesAlgebraEval Q (Q.generator hx) = x := by
  simp [reesAlgebraEval, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.lift_single]

variable {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, 0 + 1))

lemma isUnit_reesAlgebraEval (hu : IsUnit (m₁ * m₂)) : IsUnit (reesAlgebraEval Q (Q.generator h₁ * Q.generator h₂)) := by
  rwa [map_mul, reesAlgebraEval_el, reesAlgebraEval_el]

def chartEval (hu : IsUnit (m₁ * m₂)) : Q.Chart h₁ h₂ →+* K :=
  IsLocalization.Away.lift (g := reesAlgebraEval Q) (Q.generator h₁ * Q.generator h₂) (isUnit_reesAlgebraEval Q h₁ h₂ hu)

lemma chartEval_algebraMap (hu : IsUnit (m₁ * m₂)) (s : Q.bigradedAlgebra) : chartEval Q h₁ h₂ hu (algebraMap Q.bigradedAlgebra _ s) = reesAlgebraEval Q s :=
  IsLocalization.Away.lift_eq _ _ _

lemma chartEval_invSelf (hu : IsUnit (m₁ * m₂)) :
    chartEval Q h₁ h₂ hu (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) = Ring.inverse (m₁ * m₂) := by
  have h := congrArg (chartEval Q h₁ h₂ hu) (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))
  rw [map_mul, map_one, chartEval_algebraMap, map_mul, reesAlgebraEval_el, reesAlgebraEval_el] at h
  calc chartEval Q h₁ h₂ hu (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))
      = Ring.inverse (m₁ * m₂) * (m₁ * m₂) * chartEval Q h₁ h₂ hu (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) := by
        rw [Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (m₁ * m₂) := by rw [mul_assoc, h, mul_one]

lemma chartEval_form (hu : IsUnit (m₁ * m₂)) {j : ℕ} {x : K} (hx : x ∈ Q.piece (j, j)) :
    chartEval Q h₁ h₂ hu (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j) =
      x * Ring.inverse (m₁ * m₂) ^ j := by
  rw [map_mul, map_pow, chartEval_algebraMap, reesAlgebraEval_el, chartEval_invSelf]

def degreeZeroSubring : Subring (Q.Chart h₁ h₂) := (chartCoaction Q h₁ h₂).eqLocus AddMonoidAlgebra.singleZeroRingHom

lemma mem_degreeZeroSubring (z : Q.Chart h₁ h₂) : z ∈ degreeZeroSubring Q h₁ h₂ ↔ chartCoaction Q h₁ h₂ z = single 0 z := Iff.rfl

lemma form_mem_degreeZeroSubring {j : ℕ} {x : K} (hx : x ∈ Q.piece (j, j)) :
    algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j ∈ degreeZeroSubring Q h₁ h₂ :=
  (mem_degreeZeroSubring Q h₁ h₂ _).2 (chartCoaction_degreeZero_element Q h₁ h₂ hx)

lemma degreeZeroSubring_range_iff (z : Q.Chart h₁ h₂) : chartCoaction Q h₁ h₂ z = single 0 z ↔ z ∈ Set.range (degreeZeroSubring Q h₁ h₂).subtype :=
  ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨d, rfl⟩; exact d.2⟩

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] (Q : BigradedData A K) (QB : BigradedData B KB) (φK : K →+* KB)
  (hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a)) (hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν)
  {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, 0 + 1))
  {m₁' m₂' : KB} (h₁B : m₁' ∈ QB.piece (0 + 1, 0)) (h₂B : m₂' ∈ QB.piece (0, 0 + 1))

lemma mapReesAlgebra_el {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) {y : KB} (hy : y ∈ QB.piece ν) (e : φK x = y) :
    mapBigradedAlgebra Q QB (algebraMap A B) φK hα hM (Q.generator hx) = QB.generator hy := by
  subst e; exact mapBigradedAlgebra_generator hx hy

variable (e₁ : φK m₁ = m₁') (e₂ : φK m₂ = m₂')

include e₁ e₂ in
lemma isUnit_chartBaseChange_denominator : IsUnit (((algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B)).comp (mapBigradedAlgebra Q QB (algebraMap A B) φK hα hM))
    (Q.generator h₁ * Q.generator h₂)) := by
  rw [RingHom.comp_apply, map_mul, mapReesAlgebra_el Q QB φK hα hM h₁ h₁B e₁, mapReesAlgebra_el Q QB φK hα hM h₂ h₂B e₂]
  exact IsLocalization.Away.algebraMap_isUnit _

def chartBaseChange : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B :=
  IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) (isUnit_chartBaseChange_denominator Q QB φK hα hM h₁ h₂ h₁B h₂B e₁ e₂)

lemma chartBaseChange_algebraMap (s : Q.bigradedAlgebra) : chartBaseChange Q QB φK hα hM h₁ h₂ h₁B h₂B e₁ e₂ (algebraMap Q.bigradedAlgebra _ s) =
    algebraMap QB.bigradedAlgebra _ (mapBigradedAlgebra Q QB (algebraMap A B) φK hα hM s) :=
  IsLocalization.Away.lift_eq _ _ _

lemma chartBaseChange_el {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν) :
    chartBaseChange Q QB φK hα hM h₁ h₂ h₁B h₂B e₁ e₂ (algebraMap Q.bigradedAlgebra _ (Q.generator hx)) = algebraMap QB.bigradedAlgebra _ (QB.generator hxB) := by
  rw [chartBaseChange_algebraMap, mapBigradedAlgebra_generator hx hxB]

lemma chartBaseChange_invSelf : chartBaseChange Q QB φK hα hM h₁ h₂ h₁B h₂B e₁ e₂ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) =
    IsLocalization.Away.invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) := by
  set ψ := chartBaseChange Q QB φK hα hM h₁ h₂ h₁B h₂B e₁ e₂
  have hinvA := IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)
  have hinvB := IsLocalization.Away.mul_invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B)
  have h1 := congrArg ψ hinvA
  rw [map_mul, map_one, chartBaseChange_algebraMap, map_mul, mapReesAlgebra_el Q QB φK hα hM h₁ h₁B e₁, mapReesAlgebra_el Q QB φK hα hM h₂ h₂B e₂]
    at h1
  calc ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))
      = ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) *
          (algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) *
            IsLocalization.Away.invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B)) := by rw [hinvB, mul_one]
    _ = (algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) * ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))) *
          IsLocalization.Away.invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) := by ring
    _ = _ := by rw [h1, one_mul]

lemma chartBaseChange_form {j : ℕ} {x : K} (hx : x ∈ Q.piece (j, j)) (hxB : φK x ∈ QB.piece (j, j)) :
    chartBaseChange Q QB φK hα hM h₁ h₂ h₁B h₂B e₁ e₂
        (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j) =
      algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator hxB) *
        IsLocalization.Away.invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) ^ j := by
  rw [map_mul, map_pow, chartBaseChange_el, chartBaseChange_invSelf]

lemma chartBaseChange_algebraMap_base (a : A) :
    chartBaseChange Q QB φK hα hM h₁ h₂ h₁B h₂B e₁ e₂ (algebraMap A (Q.Chart h₁ h₂) a) =
      algebraMap B (QB.Chart h₁B h₂B) (algebraMap A B a) := by
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂), chartBaseChange_algebraMap, mapBigradedAlgebra_algebraMap,
    ← IsScalarTower.algebraMap_apply B QB.bigradedAlgebra (QB.Chart h₁B h₂B)]

end

section

variable (k : Type u) [Field k] [PerfectField k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K]
  [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
  [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B]

lemma map_blowupCenterIdeal_eq (l : ℕ)
    (hfree : Module.Free B (KaehlerDifferential A B)) (hrank : Module.finrank B (KaehlerDifferential A B) = l)
    (φK : K →+* KB) (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (𝔞 IS : Ideal A) (ea eb : ℕ) (ha : 1 ≤ ea) (hb : 1 ≤ eb) (𝔠 : Ideal A) (h𝔠 : 𝔠 = 𝔞 ^ ea * IS ^ eb)
    (Q : BigradedData A K) (QB : BigradedData B KB) (hQ : IsReesData Q 𝔠 IS)
    (hQB : IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B)))
    {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, 0 + 1))
    {m₁' m₂' : KB} (e₁ : φK m₁ = m₁') (e₂ : φK m₂ = m₂') (h₁B : m₁' ∈ QB.piece (0 + 1, 0)) (h₂B : m₂' ∈ QB.piece (0, 0 + 1))
    (ψ : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B)
    (hψel : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
      ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) = algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator hxB))
    (hψA : ∀ a : A, ψ (algebraMap A (Q.Chart h₁ h₂) a) = algebraMap B (QB.Chart h₁B h₂B) (algebraMap A B a)) :
    Ideal.map ψ (normalizedChartIdeal k Q h₁ h₂) = blowupCenterIdealShift k QB l h₁B h₂B := by
  subst e₁ e₂
  exact map_blowupCenterIdeal_of_smooth k A K B KB l hfree hrank φK hφK 𝔠 IS Q QB hQ hQB 0 0 m₁ m₂ h₁ h₂ h₁B h₂B ψ hψel hψA 𝔞 ea eb
    ha hb h𝔠

theorem span_map_blowupCenterSet (l : ℕ)
    (hfree : Module.Free B (KaehlerDifferential A B)) (hrank : Module.finrank B (KaehlerDifferential A B) = l)
    (φK : K →+* KB) (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (𝔞 IS : Ideal A) (ea eb : ℕ) (ha : 1 ≤ ea) (hb : 1 ≤ eb) (𝔠 : Ideal A) (h𝔠 : 𝔠 = 𝔞 ^ ea * IS ^ eb)
    (Q : BigradedData A K) (QB : BigradedData B KB) (hQ : IsReesData Q 𝔠 IS)
    (hQB : IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B)))
    (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))
    (hcB : algebraMap B KB (algebraMap A B c) ∈ QB.piece (0 + 1, 0))
    (hc'B : algebraMap B KB (algebraMap A B c') ∈ QB.piece (0, 0 + 1)) (hnzd : c * c' ∈ nonZeroDivisors A) :
    Submodule.span (Algebra.adjoin B (diagonalFractionSet QB (algebraMap A B c) (algebraMap A B c'))) (φK '' normalizedChartSet k Q c c' hc hc') =
      Submodule.span (Algebra.adjoin B (diagonalFractionSet QB (algebraMap A B c) (algebraMap A B c')))
        (blowupCenterSetShift k QB l (algebraMap A B c) (algebraMap A B c') hcB hc'B) := by
  classical
  have hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a) := fun a => RingHom.congr_fun hφK a
  have hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun ν x hx => Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange.map_mem_reesGradedPiece_baseChange φK hφK hQ hQB hx
  set ψ := chartBaseChange Q QB φK hα hM hc hc' hcB hc'B (hα c) (hα c') with hψ
  have hmap : Ideal.map ψ (normalizedChartIdeal k Q hc hc') = blowupCenterIdealShift k QB l hcB hc'B :=
    map_blowupCenterIdeal_eq k A K B KB l hfree hrank φK hφK 𝔞 IS ea eb ha hb 𝔠 h𝔠 Q QB hQ hQB hc hc' (hα c) (hα c') hcB hc'B ψ
      (fun ν x hx hxB => chartBaseChange_el Q QB φK hα hM hc hc' hcB hc'B (hα c) (hα c') hx hxB)
      (fun a => chartBaseChange_algebraMap_base Q QB φK hα hM hc hc' hcB hc'B (hα c) (hα c') a)
  have hFG : Q.bigradedAlgebra.FG := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalBirees_fg k A K 𝔠 IS Q hQ
  have huA : IsUnit (algebraMap A K (c * c')) := IsLocalization.map_units K (⟨_, hnzd⟩ : nonZeroDivisors A)
  have hmB : algebraMap B KB (algebraMap A B c) * algebraMap B KB (algebraMap A B c') =
      algebraMap B KB (algebraMap A B c * algebraMap A B c') := (map_mul _ _ _).symm
  have hφu : φK (algebraMap A K (c * c')) = algebraMap B KB (algebraMap A B c * algebraMap A B c') := by
    rw [hα, map_mul]
  have huB : IsUnit (algebraMap B KB (algebraMap A B c) * algebraMap B KB (algebraMap A B c')) := by
    rw [hmB, ← hφu]; exact huA.map φK
  have hinvφ : φK (Ring.inverse (algebraMap A K (c * c'))) =
      Ring.inverse (algebraMap B KB (algebraMap A B c * algebraMap A B c')) := by
    rw [map_ringInverse_of_isUnit φK huA, hφu]
  set RY := Algebra.adjoin B (diagonalFractionSet QB (algebraMap A B c) (algebraMap A B c')) with hRY
  set θ := chartEval QB hcB hc'B huB with hθ
  have hθform : ∀ {j : ℕ} {y : KB} (hy : y ∈ QB.piece (j, j)),
      θ (algebraMap QB.bigradedAlgebra (QB.Chart hcB hc'B) (QB.generator hy) *
        IsLocalization.Away.invSelf (S := QB.Chart hcB hc'B) (QB.generator hcB * QB.generator hc'B) ^ j) =
        y * Ring.inverse (algebraMap B KB (algebraMap A B c * algebraMap A B c')) ^ j := by
    intro j y hy
    rw [hθ, chartEval_form, hmB]
  have hfwd : φK '' normalizedChartSet k Q c c' hc hc' ⊆ blowupCenterSetShift k QB l (algebraMap A B c) (algebraMap A B c') hcB hc'B := by
    rintro _ ⟨z, ⟨j, x, hx, rfl, hmem⟩, rfl⟩
    refine ⟨j, φK x, hM _ _ hx, by rw [map_mul, map_pow, hinvφ], ?_⟩
    rw [← hmap, ← chartBaseChange_form Q QB φK hα hM hc hc' hcB hc'B (hα c) (hα c') hx]
    exact Ideal.mem_map_of_mem ψ hmem
  refine le_antisymm (Submodule.span_mono hfwd) (Submodule.span_le.mpr ?_)
  rintro w ⟨j, y, hy, rfl, hmem⟩
  let G : Set (QB.Chart hcB hc'B) := {g | ∃ (i : ℕ) (x : K) (hx : x ∈ Q.piece (i, i)),
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ i ∈
      normalizedChartIdeal k Q hc hc' ∧
    g = algebraMap QB.bigradedAlgebra (QB.Chart hcB hc'B) (QB.generator (hM _ _ hx)) *
      IsLocalization.Away.invSelf (S := QB.Chart hcB hc'B) (QB.generator hcB * QB.generator hc'B) ^ i}
  have hstep1 : blowupCenterIdealShift k QB l hcB hc'B ≤ Ideal.span G := by
    rw [← hmap, ← map_comap_blowupCenterIdeal k Q hc hc' hFG (degreeZeroSubring Q hc hc').subtype
      (fun z hz => by obtain ⟨i, x, hx, rfl⟩ := hz; exact ⟨⟨_, form_mem_degreeZeroSubring Q hc hc' hx⟩, rfl⟩), Ideal.map_map]
    rw [Ideal.map_le_iff_le_comap]
    intro d hd
    rw [Ideal.mem_comap] at hd ⊢
    apply Ideal.subset_span
    obtain ⟨i, x, hx, e⟩ := exists_eq_of_chartCoaction_degree_zero Q hc hc' (d : Q.Chart hc hc') d.2
    refine ⟨i, x, hx, ?_, ?_⟩
    · rw [← e]; exact hd
    · show ψ (d : Q.Chart hc hc') = _
      rw [e, chartBaseChange_form Q QB φK hα hM hc hc' hcB hc'B (hα c) (hα c') hx (hM _ _ hx)]
  set ρB := (degreeZeroSubring QB hcB hc'B).subtype with hρB
  set S₀ : Set (degreeZeroSubring QB hcB hc'B) := ρB ⁻¹' G with hS₀
  have hGsub : G ⊆ Set.range ρB := by
    rintro _ ⟨i, x, hx, -, rfl⟩
    exact ⟨⟨_, form_mem_degreeZeroSubring QB hcB hc'B (hM _ _ hx)⟩, rfl⟩
  have himS : ρB '' S₀ = G := Set.image_preimage_eq_of_subset hGsub
  have hdesc := comap_span_image_of_coact (chartCoaction_isTorusCoaction QB hcB hc'B) ρB Subtype.val_injective
    (degreeZeroSubring_range_iff QB hcB hc'B) S₀
  rw [himS] at hdesc
  set τ : QB.Chart hcB hc'B := algebraMap QB.bigradedAlgebra (QB.Chart hcB hc'B) (QB.generator hy) *
    IsLocalization.Away.invSelf (S := QB.Chart hcB hc'B) (QB.generator hcB * QB.generator hc'B) ^ j with hτ
  have hτD : τ ∈ degreeZeroSubring QB hcB hc'B := form_mem_degreeZeroSubring QB hcB hc'B hy
  have hτspan : (⟨τ, hτD⟩ : degreeZeroSubring QB hcB hc'B) ∈ Ideal.span S₀ := by
    rw [← hdesc, Ideal.mem_comap]
    exact hstep1 hmem
  have hD0RY : ∀ d : degreeZeroSubring QB hcB hc'B, θ (d : QB.Chart hcB hc'B) ∈ RY := by
    intro d
    obtain ⟨i, x, hx, e⟩ := exists_eq_of_chartCoaction_degree_zero QB hcB hc'B (d : QB.Chart hcB hc'B) d.2
    rw [e, hθform hx]
    exact Algebra.subset_adjoin ⟨i, x, hx, rfl⟩
  have hstep3 : ∀ d ∈ Ideal.span S₀, θ (d : QB.Chart hcB hc'B) ∈
      Submodule.span RY (φK '' normalizedChartSet k Q c c' hc hc') := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨i, x, hx, hin, e⟩ := hd
      have e' : (d : QB.Chart hcB hc'B) = _ := e
      rw [e', hθform (hM _ _ hx)]
      refine Submodule.subset_span ⟨x * Ring.inverse (algebraMap A K (c * c')) ^ i, ⟨i, x, hx, rfl, hin⟩, ?_⟩
      rw [map_mul, map_pow, hinvφ]
    | zero => rw [ZeroMemClass.coe_zero, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [AddMemClass.coe_add, RingHom.map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have e : ((a • x : degreeZeroSubring QB hcB hc'B) : QB.Chart hcB hc'B) = (a : QB.Chart hcB hc'B) * x := rfl
      rw [e, map_mul]
      have := Submodule.smul_mem _ (⟨θ (a : QB.Chart hcB hc'B), hD0RY a⟩ : RY) hx
      exact this
  have hfin := hstep3 _ hτspan
  have hw : θ τ = y * Ring.inverse (algebraMap B KB (algebraMap A B c * algebraMap A B c')) ^ j := hθform hy
  rw [← hw]
  exact hfin

include k in
theorem adjoin_chartSet_baseChange (φK : K →+* KB) (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (𝔠 IS : Ideal A) (Q : BigradedData A K) (QB : BigradedData B KB) (hQ : IsReesData Q 𝔠 IS)
    (hQB : IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B)))
    (c c' : A) (hnzd : c * c' ∈ nonZeroDivisors A) :
    Algebra.adjoin B (diagonalFractionSet QB (algebraMap A B c) (algebraMap A B c')) =
      Algebra.adjoin B (φK '' diagonalFractionSet Q c c') := by
  classical
  have hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a) := fun a => RingHom.congr_fun hφK a
  have hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun ν x hx => Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange.map_mem_reesGradedPiece_baseChange φK hφK hQ hQB hx
  have huA : IsUnit (algebraMap A K (c * c')) := IsLocalization.map_units K (⟨_, hnzd⟩ : nonZeroDivisors A)
  have hinvφ : φK (Ring.inverse (algebraMap A K (c * c'))) =
      Ring.inverse (algebraMap B KB (algebraMap A B c * algebraMap A B c')) := by
    rw [map_ringInverse_of_isUnit φK huA, hα, map_mul]
  obtain ⟨Φ, hΦ⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_baseChange_smooth k A K B KB φK hφK 𝔠 IS Q QB hQ hQB
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨j, y, hy, rfl⟩
    have hspan := mem_span_image_piece_of_baseChange φK hα hQ QB hM Φ hΦ hy
    clear hy
    induction hspan using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      refine Algebra.subset_adjoin ⟨x * Ring.inverse (algebraMap A K (c * c')) ^ j, ⟨j, x, hx, rfl⟩, ?_⟩
      rw [map_mul, map_pow, hinvφ]
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul b x _ hx =>
      rw [Algebra.smul_def, mul_assoc]
      exact mul_mem (Subalgebra.algebraMap_mem _ b) hx
  · rintro _ ⟨z, ⟨j, x, hx, rfl⟩, rfl⟩
    refine Algebra.subset_adjoin ⟨j, φK x, hM _ _ hx, ?_⟩
    rw [map_mul, map_pow, hinvφ]

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
