import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LinearIndependenceInduction
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {F : Type u} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] {j : ℕ}

abbrev baseField (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] : Subfield F :=
  (frobenius F p).fieldRange

lemma mem_ker {y : F} : y ∈ baseField F p ↔ ∃ a : F, a ^ p = y := by
  simp [RingHom.mem_fieldRange, frobenius_def]

def valuationMap (x : Fin j → F) (I : Fin j → Fin p) : F := ∏ m, x m ^ (I m : ℕ)

noncomputable def scalingFactor (x : Fin j → F) : ((Fin j → Fin p) → baseField F p) →ₗ[baseField F p] F where
  toFun z := ∑ I, (z I : F) * valuationMap x I
  map_add' z w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]; ring

lemma lambda_apply (x : Fin j → F) (z : (Fin j → Fin p) → baseField F p) : scalingFactor x z = ∑ I, (z I : F) * valuationMap x I := rfl

lemma lambda_injective (x : Fin j → F)
    (hind : ∀ c : (Fin j → Fin p) → F, ∑ I, valuationMap x I * c I ^ p = 0 → c = 0) :
    Function.Injective (scalingFactor (p := p) x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  choose a ha using fun I => mem_ker.1 (z I).2
  have h0 : a = 0 := hind a (by
    rw [lambda_apply] at hz
    rw [← hz]; exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm])
  funext I
  apply Subtype.ext
  rw [← ha I, h0]
  simp [hp.out.ne_zero]

lemma lambda_surjective (x : Fin j → F) (hx : DimensionThree.IsPullback p x) : Function.Surjective (scalingFactor (p := p) x) := by
  intro y
  obtain ⟨a, ha, -⟩ := hx y
  refine ⟨fun I => ⟨a I ^ p, mem_ker.2 ⟨a I, rfl⟩⟩, ?_⟩
  rw [lambda_apply, ha]
  exact Finset.sum_congr rfl fun I _ => by rw [mul_comm]; rfl

lemma linearIndependent_of_isBasis (x : Fin j → F) (hx : DimensionThree.IsPullback p x) :
    ∀ c : (Fin j → Fin p) → F, ∑ I, valuationMap x I * c I ^ p = 0 → c = 0 := by
  intro c hc
  obtain ⟨a, -, hu⟩ := hx 0
  have h1 := hu c (by rw [← hc]; rfl)
  have h2 := hu 0 (by simp [hp.out.ne_zero])
  rw [h1, h2]

theorem isBasis_of_linearIndependent (x s : Fin j → F) (hx : DimensionThree.IsPullback p x)
    (hs : ∀ c : (Fin j → Fin p) → F, ∑ I, valuationMap s I * c I ^ p = 0 → c = 0) : DimensionThree.IsPullback p s := by
  let ex := LinearEquiv.ofBijective (scalingFactor (p := p) x) ⟨lambda_injective x (linearIndependent_of_isBasis x hx), lambda_surjective x hx⟩
  let f := ex.symm.toLinearMap ∘ₗ scalingFactor (p := p) s
  have hf : Function.Injective f := ex.symm.injective.comp (lambda_injective s hs)
  have hfs : Function.Surjective f := LinearMap.injective_iff_surjective.1 hf
  intro y
  obtain ⟨z, hz⟩ := hfs (ex.symm y)
  have hz' : scalingFactor (p := p) s z = y := by
    have := congrArg ex hz
    simpa [f] using this
  choose a ha using fun I => mem_ker.1 (z I).2
  refine ⟨a, ?_, ?_⟩
  · rw [← hz', lambda_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]; rfl
  · intro b hb
    have hab : ∑ I, valuationMap s I * (b I - a I) ^ p = 0 := by
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ I, valuationMap s I * b I ^ p = y := by rw [hb]; rfl
      have e2 : ∑ I, valuationMap s I * a I ^ p = y := by
        rw [← hz', lambda_apply]
        exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]
      rw [e1, e2, sub_self]
    have := hs _ hab
    funext I
    exact sub_eq_zero.1 (congrFun this I)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
