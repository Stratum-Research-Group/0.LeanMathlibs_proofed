import Desingularization.LogResolution.AdditivePolynomials.CoordinateMonomialMembership
universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] {j : ℕ}

abbrev pthPowerSubfield (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] : Subfield F :=
  (frobenius F p).fieldRange

lemma mem_pthPowerSubfield {y : F} : y ∈ pthPowerSubfield F p ↔ ∃ a : F, a ^ p = y := by
  simp [RingHom.mem_fieldRange, frobenius_def]

def reducedMonomial (x : Fin j → F) (I : Fin j → Fin p) : F := ∏ m, x m ^ (I m : ℕ)

noncomputable def pBasisCombination (x : Fin j → F) : ((Fin j → Fin p) → pthPowerSubfield F p) →ₗ[pthPowerSubfield F p] F where
  toFun z := ∑ I, (z I : F) * reducedMonomial x I
  map_add' z w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]; ring

lemma pBasisCombination_apply (x : Fin j → F) (z : (Fin j → Fin p) → pthPowerSubfield F p) :
    pBasisCombination x z = ∑ I, (z I : F) * reducedMonomial x I := rfl

lemma pBasisCombination_injective (x : Fin j → F)
    (hind : ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial x I * c I ^ p = 0 → c = 0) :
    Function.Injective (pBasisCombination (p := p) x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  choose a ha using fun I => mem_pthPowerSubfield.1 (z I).2
  have h0 : a = 0 := hind a (by
    rw [pBasisCombination_apply] at hz
    rw [← hz]; exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm])
  funext I
  apply Subtype.ext
  rw [← ha I, h0]
  simp [hp.out.ne_zero]

lemma pBasisCombination_surjective (x : Fin j → F) (hx : WoundFrames.IsPBasis p x) : Function.Surjective (pBasisCombination (p := p) x) := by
  intro y
  obtain ⟨a, ha, -⟩ := hx y
  refine ⟨fun I => ⟨a I ^ p, mem_pthPowerSubfield.2 ⟨a I, rfl⟩⟩, ?_⟩
  rw [pBasisCombination_apply, ha]
  exact Finset.sum_congr rfl fun I _ => by rw [mul_comm]; rfl

lemma eq_zero_of_sum_reducedMonomial_mul_pow_eq_zero (x : Fin j → F) (hx : WoundFrames.IsPBasis p x) :
    ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial x I * c I ^ p = 0 → c = 0 := by
  intro c hc
  obtain ⟨a, -, hu⟩ := hx 0
  have h1 := hu c (by rw [← hc]; rfl)
  have h2 := hu 0 (by simp [hp.out.ne_zero])
  rw [h1, h2]

theorem isPBasis_of_reducedMonomial_independent (x s : Fin j → F) (hx : WoundFrames.IsPBasis p x)
    (hs : ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial s I * c I ^ p = 0 → c = 0) : WoundFrames.IsPBasis p s := by
  let ex := LinearEquiv.ofBijective (pBasisCombination (p := p) x) ⟨pBasisCombination_injective x (eq_zero_of_sum_reducedMonomial_mul_pow_eq_zero x hx), pBasisCombination_surjective x hx⟩
  let f := ex.symm.toLinearMap ∘ₗ pBasisCombination (p := p) s
  have hf : Function.Injective f := ex.symm.injective.comp (pBasisCombination_injective s hs)
  have hfs : Function.Surjective f := LinearMap.injective_iff_surjective.1 hf
  intro y
  obtain ⟨z, hz⟩ := hfs (ex.symm y)
  have hz' : pBasisCombination (p := p) s z = y := by
    have := congrArg ex hz
    simpa [f] using this
  choose a ha using fun I => mem_pthPowerSubfield.1 (z I).2
  refine ⟨a, ?_, ?_⟩
  · rw [← hz', pBasisCombination_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]; rfl
  · intro b hb
    have hab : ∑ I, reducedMonomial s I * (b I - a I) ^ p = 0 := by
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ I, reducedMonomial s I * b I ^ p = y := by rw [hb]; rfl
      have e2 : ∑ I, reducedMonomial s I * a I ^ p = y := by
        rw [← hz', pBasisCombination_apply]
        exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]
      rw [e1, e2, sub_self]
    have := hs _ hab
    funext I
    exact sub_eq_zero.1 (congrFun this I)

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
