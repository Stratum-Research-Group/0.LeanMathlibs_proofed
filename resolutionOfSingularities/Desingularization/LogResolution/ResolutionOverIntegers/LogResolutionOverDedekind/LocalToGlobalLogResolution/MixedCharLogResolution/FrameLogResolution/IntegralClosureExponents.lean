import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AddMonoidFaceFunctional
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ValuationGeSubmodule
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def integralClosureExponents (R : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (E : Set (Fin r → ℤ)) :
    Set (Fin r → ℤ) :=
  {q | q ∈ Q ∧ ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ a ∈ Q, 0 ≤ lam a) →
      (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → lam a = 0) → ∀ b, (∀ a ∈ E, b ≤ lam a) → b ≤ lam q}

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by field_simp
  rw [e]; exact R.mul_mem hy h.2.2

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul c a _ ha => exact R.mul_mem c.2 ha

theorem isMonoidIdeal_integralClosureExponents (R : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)
    (E : Set (Fin r → ℤ)) : IsMonoidIdeal Q (integralClosureExponents R Q e E) := by
  refine ⟨fun q hq => hq.1, fun q hq b hb => ⟨Q.add_mem hq.1 hb, fun lam h0 hF c hc => ?_⟩⟩
  have := hq.2 lam h0 hF c hc
  rw [map_add]; linarith [h0 b hb]

variable [FaithfulSMul k K]

theorem monomialSpanOfSet_integralClosureExponents_subset (hI : IntegralClosureProperties k) {R : Subalgebra k K} {r m : ℕ} (e : Fin r → Kˣ) (g : Fin m → Fin r → ℤ)
    (hQR : ∀ a ∈ AddSubmonoid.closure (Set.range g), unitMonomial e a ∈ R) (E : Set (Fin r → ℤ))
    (hE : IsMonoidIdeal (AddSubmonoid.closure (Set.range g)) E) :
    monomialSpanOfSet R e (integralClosureExponents R (AddSubmonoid.closure (Set.range g)) e E) ⊆ idealIntegralClosure R (monomialSpanOfSet R e E) := by
  set Q := AddSubmonoid.closure (Set.range g) with hQdef
  set F : Set (Fin r → ℤ) := {a | a ∈ Q ∧ IsUnitIn R (unitMonomial e a)} with hFdef
  have hFQ : F ⊆ Q := fun a ha => ha.1
  have h0 : (0 : Fin r → ℤ) ∈ F := ⟨Q.zero_mem, by rw [unitMonomial_zero]; exact isUnitIn_one R⟩
  have hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F ↔ a ∈ F ∧ b ∈ F := by
    intro a ha b hb
    constructor
    · rintro ⟨-, hu⟩
      rw [unitMonomial_add] at hu
      exact ⟨⟨ha, isUnitIn_left_of_mul (hQR a ha) (hQR b hb) hu⟩,
        ⟨hb, isUnitIn_left_of_mul (hQR b hb) (hQR a ha) (by rwa [mul_comm])⟩⟩
    · rintro ⟨⟨-, hua⟩, ⟨-, hub⟩⟩
      exact ⟨Q.add_mem ha hb, by rw [unitMonomial_add]; exact isUnitIn_mul hua hub⟩
  have hmono : ∀ q ∈ integralClosureExponents R Q e E, unitMonomial e q ∈ idealIntegralClosure R (monomialSpanOfSet R e E) := by
    intro q hq
    obtain ⟨s, ε, hεE, hgen⟩ := exists_finite_generators_of_subset_closure g hE.1
    obtain ⟨D, hD, z, hzD, c, hc, u, hu, heq⟩ := exists_nsmul_add_eq_sum_nsmul_add_of_forall_le g F hFQ h0 hface ε hgen q
      (fun lam hl0 hlF b hb => hq.2 lam hl0 (fun a ha hua => hlF a ⟨ha, hua⟩) b hb)
    set P : Submodule R K := Submodule.span R (monomialSpanOfSet R e E)
    have hεP : ∀ j, unitMonomial e (ε j) ∈ P := fun j =>
      Submodule.subset_span (Submodule.subset_span ⟨ε j, hεE j, rfl⟩)
    have hprod := prod_pow_mem_pow_sum P (fun j => unitMonomial e (ε j)) z hεP
    rw [hzD] at hprod
    have hu0 := unitMonomial_ne_zero e u
    have h1 : unitMonomial e q ^ D * unitMonomial e u = (∏ j, unitMonomial e (ε j) ^ z j) * unitMonomial e c := by
      rw [← unitMonomial_nsmul, ← unitMonomial_add, heq, unitMonomial_add, unitMonomial_sum_nsmul]
    have h2 : unitMonomial e q ^ D = (unitMonomial e c * (unitMonomial e u)⁻¹) * ∏ j, unitMonomial e (ε j) ^ z j := by
      calc unitMonomial e q ^ D = unitMonomial e q ^ D * unitMonomial e u * (unitMonomial e u)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hu0, mul_one]
        _ = _ := by rw [h1]; ring
    have hy : unitMonomial e c * (unitMonomial e u)⁻¹ ∈ R := R.mul_mem (hQR c hc) hu.2.2.2
    have hmem : unitMonomial e q ^ D ∈ P ^ D := by
      rw [h2]
      exact Submodule.smul_mem (P ^ D) (⟨_, hy⟩ : R) hprod
    have hmem' : unitMonomial e q ^ D ∈ idealIntegralClosure R ((P ^ D : Submodule R K) : Set K) := by
      apply (hI.span (R := R) (I := ((P ^ D : Submodule R K) : Set K))).2.2.1
      exact Submodule.subset_span hmem
    exact (hI.pow hD).1 hmem'
  intro x hx
  have hsub : monomialSpanOfSet R e (integralClosureExponents R Q e E) ⊆ spanIn R (idealIntegralClosure R (monomialSpanOfSet R e E)) :=
    Submodule.span_mono (by rintro y ⟨q, hq, rfl⟩; exact hmono q hq)
  have := hsub hx
  rwa [(hI.span (R := R) (I := monomialSpanOfSet R e E)).1] at this

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem idealIntegralClosure_subset_span_integralClosureExponents (hB : ChartAxioms k) (hI : IntegralClosureProperties k) {R : Subalgebra k K} (hloc : IsLocalSubalgebra R) (hnorm : IsNormal R) {r m : ℕ}
    (e : Fin r → Kˣ) (g : Fin m → Fin r → ℤ)
    (hQR : ∀ a ∈ AddSubmonoid.closure (Set.range g), unitMonomial e a ∈ R)
    (hsat : ∀ a, ∀ N : ℕ, 0 < N → N • a ∈ AddSubmonoid.closure (Set.range g) →
      a ∈ AddSubmonoid.closure (Set.range g))
    (hA : ∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K),
      IsReducedMonomialExpansion R e (AddSubmonoid.closure (Set.range g)) s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q)
    (hV : ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ AddSubmonoid.closure (Set.range g), 0 ≤ lam q) →
      (∀ q ∈ AddSubmonoid.closure (Set.range g), IsUnitIn R (unitMonomial e q) → lam q = 0) →
      (∀ q ∈ AddSubmonoid.closure (Set.range g), unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
      ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
        (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
        ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e (AddSubmonoid.closure (Set.range g)) s h →
          v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)))
    (hEm : ∀ E, IsMonoidIdeal (AddSubmonoid.closure (Set.range g)) E → ∀ q ∈ AddSubmonoid.closure (Set.range g),
      unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ AddSubmonoid.closure (Set.range g), IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E)
    (hG : ∀ E, IsMonoidIdeal (AddSubmonoid.closure (Set.range g)) E → ∀ (s : Finset (Fin r → ℤ))
      (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e (AddSubmonoid.closure (Set.range g)) s h →
      ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E))
    (E : Set (Fin r → ℤ)) (hE : IsMonoidIdeal (AddSubmonoid.closure (Set.range g)) E) :
    idealIntegralClosure R (monomialSpanOfSet R e E) ⊆ monomialSpanOfSet R e (integralClosureExponents R (AddSubmonoid.closure (Set.range g)) e E) := by
  set Q := AddSubmonoid.closure (Set.range g) with hQdef
  set F : Set (Fin r → ℤ) := {a | a ∈ Q ∧ IsUnitIn R (unitMonomial e a)} with hFdef
  have hFQ : F ⊆ Q := fun a ha => ha.1
  have h0 : (0 : Fin r → ℤ) ∈ F := ⟨Q.zero_mem, by rw [unitMonomial_zero]; exact isUnitIn_one R⟩
  have hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F ↔ a ∈ F ∧ b ∈ F := by
    intro a ha b hb
    constructor
    · rintro ⟨-, hu⟩
      rw [unitMonomial_add] at hu
      exact ⟨⟨ha, isUnitIn_left_of_mul (hQR a ha) (hQR b hb) hu⟩,
        ⟨hb, isUnitIn_left_of_mul (hQR b hb) (hQR a ha) (by rwa [mul_comm])⟩⟩
    · rintro ⟨⟨-, hua⟩, ⟨-, hub⟩⟩
      exact ⟨Q.add_mem ha hb, by rw [unitMonomial_add]; exact isUnitIn_mul hua hub⟩
  obtain ⟨mu, hmu0, hmuF, hmuP⟩ := exists_addMonoidHom_nonneg_pos_off_face g F hFQ h0 hface hsat
  have hMER : monomialSpanOfSet R e E ⊆ R := spanIn_subset_of_subset (by rintro y ⟨a, ha, rfl⟩; exact hQR a (hE.1 ha))
  have h1max : (1 : K) ∉ nonunitMonomialIdeal R e Q := by
    intro h1
    have : (1 : K) ∈ spanIn R (nonUnitsIn R) := Submodule.span_mono (by rintro y ⟨-, -, -, hy⟩; exact hy) h1
    rw [hB.nonU_add hloc] at this
    exact this.2 (isUnitIn_one R)
  intro x hx
  have hxR : x ∈ R := (hI.sub hnorm hMER hx).1
  by_cases hx0 : x = 0
  · rw [hx0]; exact Submodule.zero_mem _
  obtain ⟨s, h, hexp, rfl⟩ := hA x hxR hx0
  refine (hG _ (isMonoidIdeal_integralClosureExponents R Q e E) s h hexp).2 fun q0 hq0 => ?_
  have hq0Q : q0 ∈ Q := hexp.1 hq0
  refine (hEm _ (isMonoidIdeal_integralClosureExponents R Q e E) q0 hq0Q).2 ⟨0, Q.zero_mem, by rw [unitMonomial_zero]; exact isUnitIn_one R, ?_⟩
  rw [add_zero]
  refine ⟨hq0Q, fun lam hl0 hlF bnd hbnd => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set N : ℕ := (mu q0).toNat + 1 with hN
  set lam' : (Fin r → ℤ) →+ ℤ := N • lam + mu with hlam'
  have hl' : ∀ q, lam' q = (N : ℤ) * lam q + mu q := fun q => by simp [lam']
  obtain ⟨v, hv, hv0, hvexp⟩ := hV lam'
    (fun q hq => by rw [hl']; exact add_nonneg (mul_nonneg (by positivity) (hl0 q hq)) (hmu0 q hq))
    (fun q hq hu => by rw [hl', hlF q hq hu, hmuF q ⟨hq, hu⟩]; ring)
    (fun q hq hn => by
      rw [hl']
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (hl0 q hq)) (hmuP q hq fun hF => hn.2 hF.2))
  have hvR : ∀ y ∈ R, 0 ≤ v y := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [(hv0 y hy).2 hy0]; exact le_top
    obtain ⟨s', h', hexp', rfl⟩ := hA y hy hy0
    rw [hvexp s' h' hexp']
    refine Finset.le_inf fun q hq => ?_
    have := (hl' q).symm ▸ add_nonneg (mul_nonneg (by positivity) (hl0 q (hexp'.1 hq))) (hmu0 q (hexp'.1 hq))
    exact_mod_cast this
  have hvmono : ∀ a ∈ Q, v (unitMonomial e a) = ((lam' a : ℤ) : WithTop ℤ) := by
    intro a ha
    have hex1 : IsReducedMonomialExpansion R e Q {a} (fun _ => 1) := by
      refine ⟨by simpa using ha, fun q hq q' hq' _ => ?_, fun q _ => ⟨R.one_mem, h1max⟩⟩
      rw [Finset.mem_singleton] at hq hq'; rw [hq, hq']
    have := hvexp {a} (fun _ => 1) hex1
    simpa using this
  have hbound := le_valuation_of_mem_idealIntegralClosure hv hv0 hvR (S := {f | ∃ q ∈ E, f = unitMonomial e q}) (N * bnd) (by
    rintro y ⟨a, ha, rfl⟩
    refine ⟨hQR a (hE.1 ha), ?_⟩
    rw [hvmono a (hE.1 ha), hl']
    have h1 : (N : ℤ) * bnd ≤ N * lam a := mul_le_mul_of_nonneg_left (hbnd a ha) (by positivity)
    exact_mod_cast (show (N : ℤ) * bnd ≤ N * lam a + mu a by linarith [hmu0 a (hE.1 ha)])) hxR hx
  rw [hvexp s h hexp] at hbound
  have h2 := le_trans hbound (Finset.inf_le hq0)
  have h3 : (N : ℤ) * bnd ≤ lam' q0 := by exact_mod_cast h2
  rw [hl'] at h3
  have h4 : (N : ℤ) * lam q0 ≤ N * (bnd - 1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h5 : mu q0 ≤ (mu q0).toNat := Int.self_le_toNat _
  have h6 : ((N : ℕ) : ℤ) = ((mu q0).toNat : ℤ) + 1 := by rw [hN]; push_cast; ring
  nlinarith

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
