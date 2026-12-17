import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceCharacter
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialValuation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {κd : Type u} [Field κd] [CharP κd p] {redd : Λ →+* κd} {eed md : ℕ} {sbd : Fin eed → Λ} {td : Fin md → Λ} {phd : Λ →+* Λ} {A A' : Subalgebra Λ K} {r : ℕ}
  {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
  (hA' : A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P' : Ideal A'} (hP' : P'.IsPrime) (T : SubalgebraToricChart p A Q e α) (hQQ' : Q ≤ Q')
  {dd : ℕ} (κ : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q') →ₗ[ℤ] (Fin dd → ℤ))
  (sec : (Fin dd → ℤ) →ₗ[ℤ] Submodule.span ℤ (unitFaceOfLocalization A' P' e Q'))
  (hker : ∀ g, κ g = 0 ↔ (g : Fin r → ℤ) ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'})
  (hκs : ∀ v, κ (sec v) = v)

theorem faceExponentMap_eq_of_mem {x : Fin r → ℤ} (h : x ∈ unitFaceOfLocalization A' P' e Q') : faceExponentMap κ x = κ (toSpan h) := by
  simp [faceExponentMap, h]

theorem coe_faceUnitOfExponent_of_mem {x : Fin r → ℤ} (h : x ∈ unitFaceOfLocalization A' P' e Q') :
    (faceUnitOfExponent hA' hP' T hQQ' κ sec hker hκs x : K) = unitMonomial e (x - (sec (faceExponentMap κ x) : Fin r → ℤ)) := by
  rw [faceExponentMap_eq_of_mem κ h]; simp [faceUnitOfExponent, h]

open Classical in
theorem monoidAlgebraLift_ne_zero_of_isUnitIn_evalMonomials (f : AddMonoidAlgebra A Q') (hfu : IsUnitIn (localizationAt A' P') (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.evalMonomials A Q' e f)) :
    monoidAlgebraLift (constantRingHom (dd := dd) hA' (P' := P') (Q := Q) (e := e)) (faceCharacter hA' hP' T hQQ' κ sec hker hκs) f ≠ 0 := by
  intro h0
  let Y : (Fin dd → ℤ) → localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') := fun v => ∑ q ∈ f.coeff.support,
    if ((q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q' ∧ faceExponentMap κ (q : Fin r → ℤ) = v) then
      Subalgebra.inclusion (le_localizationAt A _) (f.coeff q) * faceUnitOfExponent hA' hP' T hQQ' κ sec hker hκs (q : Fin r → ℤ) else 0
  have hY : ∀ v, Y v ∈ monomialMaxIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q := by
    intro v
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := congrArg (fun z => z.coeff v) h0
    simp only [monoidAlgebraLift_eq_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_constantRingHom_mul_faceCharacter,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [← h1, map_sum]
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> simp
  have hmemM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.evalMonomials A Q' e f ∈ nonunitMonomialIdeal (localizationAt A' P') e Q' := by
    unfold nonunitMonomialIdeal
    rw [evalMonomials_eq_sum, ← Finset.sum_filter_add_sum_filter_not f.coeff.support
      (fun q : Q' => (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q')]
    apply add_mem_spanIn
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Q' => faceExponentMap κ (q : Fin r → ℤ))
        (t := (f.coeff.support.filter (fun q : Q' => (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q')).image
          (fun q : Q' => faceExponentMap κ (q : Fin r → ℤ))) (fun q hq => Finset.mem_image_of_mem _ hq)]
      apply sum_mem_spanIn; intro v _
      have heq : (∑ q ∈ ((f.coeff.support.filter (fun q : Q' => (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q')).filter
          (fun q : Q' => faceExponentMap κ (q : Fin r → ℤ) = v)), (f.coeff q : K) * unitMonomial e (q : Fin r → ℤ)) =
          unitMonomial e (sec v : Fin r → ℤ) * (Y v : K) := by
        rw [Finset.filter_filter, Finset.sum_filter]
        simp only [Y, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        by_cases hq : (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q' ∧ faceExponentMap κ (q : Fin r → ℤ) = v
        · rw [if_pos hq, if_pos hq, Subalgebra.coe_mul, Subalgebra.coe_inclusion, coe_faceUnitOfExponent_of_mem hA' hP' T hQQ' κ sec hker hκs hq.1,
            hq.2]
          have : unitMonomial e (sec v : Fin r → ℤ) * unitMonomial e ((q : Fin r → ℤ) - (sec v : Fin r → ℤ)) = unitMonomial e q := by
            rw [← unitMonomial_add]; congr 1; abel
          rw [mul_left_comm, this]
        · rw [if_neg hq, if_neg hq]; simp
      rw [heq]
      exact mul_mem_spanIn (unitMonomial_mem_localizationAt_of_mem_span hA' hP' (sec v).2) (nonunitMonomialIdeal_contractIdeal_subset hA' hP' T hQQ' (hY v))
    · apply sum_mem_spanIn; intro q hq
      rw [Finset.mem_filter] at hq
      exact mul_mem_spanIn (le_localizationAt A' P' (le_of_eq_adjoin_union_unitMonomial hA' (f.coeff q).2))
        (Submodule.subset_span (show unitMonomial e (q : Fin r → ℤ) ∈
          {x | ∃ q ∈ Q', x = unitMonomial e q ∧ x ∈ nonUnitsIn (localizationAt A' P')} from
          ⟨q, q.2, rfl, le_localizationAt A' P' (unitMonomial_mem_of_eq_adjoin hA' q.2), fun hu => hq.2 ⟨q.2, hu⟩⟩))
  exact not_isUnitIn_of_mem_spanIn hP' (S := {x | ∃ q ∈ Q', x = unitMonomial e q ∧ x ∈ nonUnitsIn (localizationAt A' P')})
    (fun x hx => by obtain ⟨_, _, _, hn⟩ := hx; exact hn) hmemM hfu

end


section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} [Fact p.Prime] {κd : Type u} [Field κd] [CharP κd p] {redd : Λ →+* κd} {eed md : ℕ} {sbd : Fin eed → Λ} {td : Fin md → Λ} {phd : Λ →+* Λ} {A A' : Subalgebra Λ K}
  {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
  (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κd redd sbd td phd) (hpu : ¬ IsUnit (p : Λ))
  (hA' : A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P : Ideal A} (hP : P.IsPrime) {P' : Ideal A'} (hP' : P'.IsPrime) (hRR' : localizationAt A P ≤ localizationAt A' P')
  (T : SubalgebraToricChart p A Q e α) (hQQ' : Q ≤ Q')
  {dd : ℕ} (κ : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q') →ₗ[ℤ] (Fin dd → ℤ))
  (sec : (Fin dd → ℤ) →ₗ[ℤ] Submodule.span ℤ (unitFaceOfLocalization A' P' e Q'))
  (hker : ∀ g, κ g = 0 ↔ (g : Fin r → ℤ) ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'})
  (hκs : ∀ v, κ (sec v) = v)

include hM hB hpu hP hP' hRR' T hQQ' in
theorem classSum_not_mem_nonunitMonomialIdeal {s : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → K} (hEx : IsReducedMonomialExpansion (localizationAt A P) e Q s h)
    {c : Finset (Fin r → ℤ)} (hcs : c ⊆ s) {q₀ : Fin r → ℤ} (hq₀ : q₀ ∈ c) {β : A} (hβP : β ∉ P)
    (D : Fin r → ℤ) (hx : ∀ q ∈ c, q + D ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'}) :
    ¬ ((∑ q ∈ c, (β : K) * h q * unitMonomial e (q + D)) ∈ nonunitMonomialIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q) := by
  intro hmem
  set η := contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P'
  have hη : η.IsPrime := contractIdeal_isPrime _ hP'
  have hF1 : IsFace Q {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'} := (faceOf_unitExponents hA').inter_of_le hQQ'
  obtain ⟨u₀, hu₀, hu₀c⟩ := exists_add_mem_of_mem_span hF1 c (fun q => q + D) hx
  set C : Fin r → ℤ := D + u₀
  have hR1 : ∀ a : A, (a : K) ∈ localizationAt A η := fun a => le_localizationAt A η a.2
  have hZ : unitMonomial e u₀ * (∑ q ∈ c, (β : K) * h q * unitMonomial e (q + D)) =
      (β : K) * ∑ q ∈ c, unitMonomial e (q + C) * h q := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    have : unitMonomial e u₀ * unitMonomial e (q + D) = unitMonomial e (q + C) := by
      rw [← unitMonomial_add]; congr 1; simp only [C]; abel
    calc unitMonomial e u₀ * ((β : K) * h q * unitMonomial e (q + D)) = (β : K) * h q * (unitMonomial e u₀ * unitMonomial e (q + D)) := by ring
      _ = _ := by rw [this]; ring
  have hmem2 : (β : K) * ∑ q ∈ c, unitMonomial e (q + C) * h q ∈ nonunitMonomialIdeal (localizationAt A η) e Q := by
    rw [← hZ]; exact mul_mem_spanIn (hR1 ⟨_, (T).emem _ hu₀.1⟩) hmem
  obtain ⟨t, ht, htm⟩ := exists_mul_mem_spanIn_of_mem_spanIn_localizationAt hη hmem2
  have hinj : Set.InjOn (fun q => q + C) (c : Set (Fin r → ℤ)) := fun a _ b _ hab => add_right_cancel hab
  have hEx' : IsReducedMonomialExpansion (localizationAt A P) e Q (c.image (fun q => q + C)) (fun m => h (m - C)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      have := hu₀c q hq
      have h2 : q + C = q + D + u₀ := by simp only [C]; abel
      rw [h2]; exact this.1
    · intro m hm m' hm' hdiv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hm'
      have : unitMonomial e (q' + C) / unitMonomial e (q + C) = unitMonomial e q' / unitMonomial e q := by
        rw [unitMonomial_add e q' C, unitMonomial_add e q C, mul_div_mul_right _ _ (unitMonomial_ne_zero e C)]
      rw [this] at hdiv
      rw [hEx.2.1 q (hcs hq) q' (hcs hq') hdiv]
    · intro m hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      simp only [add_sub_cancel_right]
      exact hEx.2.2 q (hcs hq)
  have hsum : (∑ m ∈ c.image (fun q => q + C), unitMonomial e m * h (m - C)) = ∑ q ∈ c, unitMonomial e (q + C) * h q := by
    rw [Finset.sum_image hinj]; simp only [add_sub_cancel_right]
  have hFR : ∀ q ∈ Q, IsUnitIn (localizationAt A P) (unitMonomial e q) → q ∈ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'} :=
    fun q hq hu => ⟨hq, hQQ' hq, isUnitIn_of_le hRR' hu⟩
  have hs'F : ∀ m ∈ c.image (fun q => q + C), m ∈ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'} := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
    have := hu₀c q hq
    have h2 : q + C = q + D + u₀ := by simp only [C]; abel
    rw [h2]; exact this
  have hne : (c.image (fun q => q + C)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hq₀⟩
  have htβR : ((t * β : A) : K) ∈ localizationAt A P := le_localizationAt A P (t * β).2
  have hgen : {f | ∃ q ∈ Q, f = unitMonomial e q ∧ f ∈ nonUnitsIn (localizationAt A η)} ⊆
      {f | ∃ q ∈ {q | q ∈ Q ∧ q ∉ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'}}, f = unitMonomial e q} := by
    rintro f ⟨q, hq, rfl, hn⟩
    exact ⟨q, ⟨hq, fun h' => hn.2 ((isUnitIn_unitMonomial_iff_mem_unitFace hA' hP' T hQQ' hq).2 h'.2)⟩, rfl⟩
  have htn : ((t * β : A) : K) ∉ monomialSpanOfSet (localizationAt A P) e {q | q ∈ Q ∧ q ∉ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'}} := by
    intro hin
    have h1 := spanIn_subset_of_le (localizationAt_le_localizationAt_contractIdeal hA' hP hP' hRR') hin
    have h2 : ¬ IsUnitIn (localizationAt A η) ((t * β : A) : K) := by
      apply not_isUnitIn_of_mem_spanIn hη (S := {f | ∃ q ∈ {q | q ∈ Q ∧ q ∉ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'}}, f = unitMonomial e q}) _ h1
      rintro f ⟨q, ⟨hq, hqF⟩, rfl⟩
      exact ⟨hR1 ⟨_, (T).emem _ hq⟩, fun hu => hqF ⟨hq, (isUnitIn_unitMonomial_iff_mem_unitFace hA' hP' T hQQ' hq).1 hu⟩⟩
    apply h2
    rw [isUnitIn_localizationAt_iff hη]
    intro hin'
    rcases hη.mem_or_mem hin' with h3 | h3
    · exact ht h3
    · exact hβP (contractIdeal_le hA' hP hP' hRR' h3)
  apply mul_sum_not_mem_monomialSpanOfSet hM hB hpu T ⟨P, hP, rfl⟩ hF1 hFR hEx' hs'F hne htβR htn
  rw [hsum]
  have := spanIn_mono hgen (spanIn_subset_of_le (le_localizationAt A P) htm)
  have h3 : ((t * β : A) : K) * (∑ q ∈ c, unitMonomial e (q + C) * h q) = (t : K) * ((β : K) * ∑ q ∈ c, unitMonomial e (q + C) * h q) := by
    push_cast; ring
  rw [h3]; unfold monomialSpanOfSet; exact this

end


section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} [Fact p.Prime] {κd : Type u} [Field κd] [CharP κd p] {redd : Λ →+* κd} {eed md : ℕ} {sbd : Fin eed → Λ} {td : Fin md → Λ} {phd : Λ →+* Λ} {A A' : Subalgebra Λ K}
  {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
  (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κd redd sbd td phd) (hpu : ¬ IsUnit (p : Λ))
  (hA' : A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P : Ideal A} (hP : P.IsPrime) {P' : Ideal A'} (hP' : P'.IsPrime) (hRR' : localizationAt A P ≤ localizationAt A' P')
  (T : SubalgebraToricChart p A Q e α) (hQQ' : Q ≤ Q')
  {dd : ℕ} (κ : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q') →ₗ[ℤ] (Fin dd → ℤ))
  (sec : (Fin dd → ℤ) →ₗ[ℤ] Submodule.span ℤ (unitFaceOfLocalization A' P' e Q'))
  (hker : ∀ g, κ g = 0 ↔ (g : Fin r → ℤ) ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'})
  (hκs : ∀ v, κ (sec v) = v)

include hM hB hpu hP hRR' in
open Classical in
theorem monoidAlgebraLift_classSum_ne_zero {s : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → K} (hEx : IsReducedMonomialExpansion (localizationAt A P) e Q s h)
    {c : Finset (Fin r → ℤ)} (hcs : c ⊆ s) {q₀ : Fin r → ℤ} (hq₀ : q₀ ∈ c) {w : Fin r → ℤ}
    (hw : ∀ q ∈ c, q - q₀ + w ∈ unitFaceOfLocalization A' P' e Q') {β : A} (hβP : β ∉ P) (hβ : ∀ q ∈ c, (β : K) * h q ∈ A) :
    monoidAlgebraLift (constantRingHom (dd := dd) hA' (P' := P') (Q := Q) (e := e)) (faceCharacter hA' hP' T hQQ' κ sec hker hκs)
      (∑ x ∈ c.attach, AddMonoidAlgebra.single (⟨(x : Fin r → ℤ) - q₀ + w, (hw x x.2).1⟩ : Q')
        (⟨(β : K) * h x, hβ x x.2⟩ : A)) ≠ 0 := by
  intro h0
  set v₀ := faceExponentMap κ (q₀ - q₀ + w)
  let Y : localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') := ∑ x ∈ c.attach,
    if ((x : Fin r → ℤ) - q₀ + w ∈ unitFaceOfLocalization A' P' e Q' ∧ faceExponentMap κ ((x : Fin r → ℤ) - q₀ + w) = v₀) then
      Subalgebra.inclusion (le_localizationAt A _) (⟨(β : K) * h x, hβ x x.2⟩ : A) *
        faceUnitOfExponent hA' hP' T hQQ' κ sec hker hκs ((x : Fin r → ℤ) - q₀ + w) else 0
  have hY : Y ∈ monomialMaxIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := congrArg (fun z => z.coeff v₀) h0
    simp only [map_sum, monoidAlgebraLift_single, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_constantRingHom_mul_faceCharacter,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [← h1, map_sum]
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> simp
  set D : Fin r → ℤ := -q₀ + w - (sec v₀ : Fin r → ℤ)
  set cv := c.filter (fun q => faceExponentMap κ (q - q₀ + w) = v₀)
  have hYK : (Y : K) = ∑ q ∈ cv, (β : K) * h q * unitMonomial e (q + D) := by
    simp only [Y, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_filter, ← Finset.sum_attach c]
    apply Finset.sum_congr rfl; intro x _
    have hxF := hw x x.2
    by_cases hk : faceExponentMap κ ((x : Fin r → ℤ) - q₀ + w) = v₀
    · rw [if_pos ⟨hxF, hk⟩, if_pos hk, Subalgebra.coe_mul, Subalgebra.coe_inclusion,
        coe_faceUnitOfExponent_of_mem hA' hP' T hQQ' κ sec hker hκs hxF, hk]
      simp only [D]
      congr 2; abel
    · rw [if_neg (fun h' => hk h'.2), if_neg hk]; rfl
  apply classSum_not_mem_nonunitMonomialIdeal hM hB hpu hA' hP hP' hRR' T hQQ' hEx (c := cv)
    (fun q hq => hcs (Finset.mem_of_mem_filter q hq)) (Finset.mem_filter.2 ⟨hq₀, rfl⟩) hβP D
  · intro q hq
    obtain ⟨hqc, hk⟩ := Finset.mem_filter.1 hq
    have hqF := hw q hqc
    have h0' : κ (toSpan hqF - sec v₀) = 0 := by
      rw [map_sub, hκs, ← faceExponentMap_eq_of_mem κ hqF, hk, sub_self]
    have := (hker _).1 h0'
    simp only [Submodule.coe_sub] at this
    have h2 : q + D = (q - q₀ + w) - (sec v₀ : Fin r → ℤ) := by
      simp only [D]; abel
    rw [h2]; exact this
  · rw [← hYK]; exact hY

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialValuation
