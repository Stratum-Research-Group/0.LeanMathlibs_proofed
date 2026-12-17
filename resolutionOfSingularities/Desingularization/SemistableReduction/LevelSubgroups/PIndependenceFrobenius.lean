import Desingularization.SemistableReduction.LevelSubgroups.MonomialCombinationMembership
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] {j : ℕ}

abbrev frobeniusFieldRange (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] : Subfield F :=
  (frobenius F p).fieldRange

lemma mem_frobeniusFieldRange {y : F} : y ∈ frobeniusFieldRange F p ↔ ∃ a : F, a ^ p = y := by
  simp [RingHom.mem_fieldRange, frobenius_def]

def restrictedMonomial (x : Fin j → F) (I : Fin j → Fin p) : F := ∏ m, x m ^ (I m : ℕ)

noncomputable def monomialCombination (x : Fin j → F) : ((Fin j → Fin p) → frobeniusFieldRange F p) →ₗ[frobeniusFieldRange F p] F where
  toFun z := ∑ I, (z I : F) * restrictedMonomial x I
  map_add' z w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]; ring

lemma monomialCombination_apply (x : Fin j → F) (z : (Fin j → Fin p) → frobeniusFieldRange F p) :
    monomialCombination x z = ∑ I, (z I : F) * restrictedMonomial x I := rfl

lemma monomialCombination_injective (x : Fin j → F)
    (hind : ∀ c : (Fin j → Fin p) → F, ∑ I, restrictedMonomial x I * c I ^ p = 0 → c = 0) :
    Function.Injective (monomialCombination (p := p) x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  choose a ha using fun I => mem_frobeniusFieldRange.1 (z I).2
  have h0 : a = 0 := hind a (by
    rw [monomialCombination_apply] at hz
    rw [← hz]; exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm])
  funext I
  apply Subtype.ext
  rw [← ha I, h0]
  simp [hp.out.ne_zero]

lemma monomialCombination_surjective (x : Fin j → F) (hx : UnipotentFrames.IsPBasis p x) : Function.Surjective (monomialCombination (p := p) x) := by
  intro y
  obtain ⟨a, ha, -⟩ := hx y
  refine ⟨fun I => ⟨a I ^ p, mem_frobeniusFieldRange.2 ⟨a I, rfl⟩⟩, ?_⟩
  rw [monomialCombination_apply, ha]
  exact Finset.sum_congr rfl fun I _ => by rw [mul_comm]; rfl

lemma eq_zero_of_sum_restrictedMonomial_mul_pow_eq_zero (x : Fin j → F) (hx : UnipotentFrames.IsPBasis p x) :
    ∀ c : (Fin j → Fin p) → F, ∑ I, restrictedMonomial x I * c I ^ p = 0 → c = 0 := by
  intro c hc
  obtain ⟨a, -, hu⟩ := hx 0
  have h1 := hu c (by rw [← hc]; rfl)
  have h2 := hu 0 (by simp [hp.out.ne_zero])
  rw [h1, h2]

theorem isPBasis_of_pIndependent (x s : Fin j → F) (hx : UnipotentFrames.IsPBasis p x)
    (hs : ∀ c : (Fin j → Fin p) → F, ∑ I, restrictedMonomial s I * c I ^ p = 0 → c = 0) : UnipotentFrames.IsPBasis p s := by
  let ex := LinearEquiv.ofBijective (monomialCombination (p := p) x) ⟨monomialCombination_injective x (eq_zero_of_sum_restrictedMonomial_mul_pow_eq_zero x hx), monomialCombination_surjective x hx⟩
  let f := ex.symm.toLinearMap ∘ₗ monomialCombination (p := p) s
  have hf : Function.Injective f := ex.symm.injective.comp (monomialCombination_injective s hs)
  have hfs : Function.Surjective f := LinearMap.injective_iff_surjective.1 hf
  intro y
  obtain ⟨z, hz⟩ := hfs (ex.symm y)
  have hz' : monomialCombination (p := p) s z = y := by
    have := congrArg ex hz
    simpa [f] using this
  choose a ha using fun I => mem_frobeniusFieldRange.1 (z I).2
  refine ⟨a, ?_, ?_⟩
  · rw [← hz', monomialCombination_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]; rfl
  · intro b hb
    have hab : ∑ I, restrictedMonomial s I * (b I - a I) ^ p = 0 := by
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ I, restrictedMonomial s I * b I ^ p = y := by rw [hb]; rfl
      have e2 : ∑ I, restrictedMonomial s I * a I ^ p = y := by
        rw [← hz', monomialCombination_apply]
        exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]
      rw [e1, e2, sub_self]
    have := hs _ hab
    funext I
    exact sub_eq_zero.1 (congrFun this I)

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
