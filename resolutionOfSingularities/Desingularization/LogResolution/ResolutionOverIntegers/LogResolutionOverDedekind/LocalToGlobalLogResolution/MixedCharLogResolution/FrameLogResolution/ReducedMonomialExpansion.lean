import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IntegralClosureExponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExtensionByClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem forall_le_of_isReducedMonomialExpansion_of_unit_mul_mem (hB : ChartAxioms k) {R R' : Subalgebra k K} (hloc' : IsLocalSubalgebra R') (hRR' : R ≤ R') {r m : ℕ}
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
    (h1max : (1 : K) ∉ nonunitMonomialIdeal R e (AddSubmonoid.closure (Set.range g)))
    (lam : (Fin r → ℤ) →+ ℤ) (hl0 : ∀ q ∈ AddSubmonoid.closure (Set.range g), 0 ≤ lam q)
    (hlF : ∀ q ∈ AddSubmonoid.closure (Set.range g), IsUnitIn R' (unitMonomial e q) → lam q = 0)
    (E' : Set (Fin r → ℤ)) (bnd : ℤ)
    (hE' : ∀ a ∈ E', a ∈ AddSubmonoid.closure (Set.range g) ∧ bnd ≤ lam a)
    {t f : K} (htR : t ∈ R) (ht : IsUnitIn R' t) (hfR : f ∈ R)
    (htf : t * f ∈ spanIn R {x | ∃ a ∈ E', x = unitMonomial e a})
    (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K)
    (hexp : IsReducedMonomialExpansion R e (AddSubmonoid.closure (Set.range g)) s h) (hf : f = ∑ q ∈ s, unitMonomial e q * h q) :
    ∀ q ∈ s, bnd ≤ lam q := by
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
  have ht0 : t ≠ 0 := ht.2.1
  obtain ⟨st, ht', hexpt, htsum⟩ := hA t htR ht0
  have hq0 : ∃ q0 ∈ st, IsUnitIn R' (unitMonomial e q0) := by
    by_contra hno
    push_neg at hno
    have hmem : t ∈ spanIn R' (nonUnitsIn R') := by
      rw [htsum]
      refine Submodule.sum_mem _ fun q hq => ?_
      have hqQ : q ∈ Q := hexpt.1 hq
      have hnu : unitMonomial e q ∈ nonUnitsIn R' := ⟨hRR' (hQR q hqQ), hno q hq⟩
      have : unitMonomial e q * ht' q = (⟨ht' q, hRR' (hexpt.2.2 q hq).1⟩ : R') • unitMonomial e q := by
        change _ = ht' q * unitMonomial e q; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hnu)
    rw [hB.nonU_add hloc'] at hmem
    exact hmem.2 ht
  obtain ⟨q0, hq0s, hq0u⟩ := hq0
  have hq0Q : q0 ∈ Q := hexpt.1 hq0s
  intro q hq
  have hqQ : q ∈ Q := hexp.1 hq
  by_contra hlt
  rw [not_le] at hlt
  set N : ℕ := (mu q).toNat + (mu q0).toNat + 1 with hN
  set lam' : (Fin r → ℤ) →+ ℤ := N • lam + mu with hlam'
  have hl' : ∀ q, lam' q = (N : ℤ) * lam q + mu q := fun q => by simp [lam']
  obtain ⟨v, hv, hv0, hvexp⟩ := hV lam'
    (fun q hq => by rw [hl']; exact add_nonneg (mul_nonneg (by positivity) (hl0 q hq)) (hmu0 q hq))
    (fun q hq hu => by rw [hl', hlF q hq (isUnitIn_of_le hRR' hu), hmuF q ⟨hq, hu⟩]; ring)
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
  have hspan : Submodule.span R {x | ∃ a ∈ E', x = unitMonomial e a} ≤ valuationGeSubmodule hv hv0 hvR ((N : ℤ) * bnd) := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨a, ha, rfl⟩
    obtain ⟨haQ, hba⟩ := hE' a ha
    refine ⟨hQR a haQ, ?_⟩
    rw [hvmono a haQ, hl']
    have h1 : (N : ℤ) * bnd ≤ N * lam a := mul_le_mul_of_nonneg_left hba (by positivity)
    exact_mod_cast (show (N : ℤ) * bnd ≤ N * lam a + mu a by linarith [hmu0 a haQ])
  have hlow : ((N * bnd : ℤ) : WithTop ℤ) ≤ v (t * f) := (hspan htf).2
  rw [(hv t htR f hfR).1] at hlow
  have hvt : v t ≤ ((mu q0 : ℤ) : WithTop ℤ) := by
    rw [htsum, hvexp st ht' hexpt]
    refine le_trans (Finset.inf_le hq0s) ?_
    rw [hl', hlF q0 hq0Q hq0u]; simp
  have hvf : v f ≤ ((lam' q : ℤ) : WithTop ℤ) := by
    rw [hf, hvexp s h hexp]; exact Finset.inf_le hq
  have hsum := le_trans hlow (add_le_add hvt hvf)
  have h3 : (N : ℤ) * bnd ≤ mu q0 + lam' q := by exact_mod_cast hsum
  rw [hl'] at h3
  have h4 : (N : ℤ) * lam q ≤ N * (bnd - 1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h5 : mu q ≤ (mu q).toNat := Int.self_le_toNat _
  have h6 : mu q0 ≤ (mu q0).toNat := Int.self_le_toNat _
  have h7 : (N : ℤ) = (mu q).toNat + (mu q0).toNat + 1 := by rw [hN]; push_cast; ring
  nlinarith

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExtensionByClosure
