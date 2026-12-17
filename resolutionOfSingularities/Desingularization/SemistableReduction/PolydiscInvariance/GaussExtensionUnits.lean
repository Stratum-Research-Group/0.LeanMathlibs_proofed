import Desingularization.SemistableReduction.PolydiscInvariance.RescaledSeriesOfExtension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def sumFinOneEquiv (s : ℕ) : Fin 1 ⊕ Fin s ≃ Fin (s + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 s))

theorem sumFinOneEquiv_inl (s : ℕ) (a : Fin 1) : sumFinOneEquiv s (Sum.inl a) = 0 := by
  rw [Fin.fin_one_eq_zero a]; ext; simp [sumFinOneEquiv]

theorem sumFinOneEquiv_inr (s : ℕ) (a : Fin s) : sumFinOneEquiv s (Sum.inr a) = a.succ := by
  ext; simp [sumFinOneEquiv, Nat.add_comm]

theorem isGaussExtension_cons_of_ratFunc (hGE : GaussExtensionProperties k) {s : ℕ} {m₀ : ℝ} {c : Fin s → ℝ} (hm0 : 0 < m₀) (hc : ∀ b, 0 < c b)
    {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} {i₁ : RatFunc K →ₐ[k] K'}
    (hi₁ : ∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) (hi₁X : i₁ RatFunc.X = v 0)
    (hV₁ : IsPureTranscendentalExtension i₁ (fun b : Fin s => v b.succ)) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {η₁p : Desingularization.LogRegularModels.SeminormPoint k (RatFunc K)} {η₁' : Desingularization.LogRegularModels.SeminormPoint k K'}
    (h1 : IsGaussExtension (toRatFunc k K) ![RatFunc.X] ![m₀] η₁ η₁p) (h2 : IsGaussExtension i₁ (fun b : Fin s => v b.succ) c η₁p η₁') :
    IsGaussExtension i v (Fin.cons m₀ c) η₁ η₁' := by
  have hcc : ∀ a, 0 < (Fin.cons m₀ c : Fin (s + 1) → ℝ) a := fun a => Fin.cases hm0 (fun b => hc b) a
  obtain ⟨-, hT⟩ := hGE.trans (i := toRatFunc k K) (i' := i₁) (v := ![RatFunc.X]) (v' := fun b : Fin s => v b.succ) (v'' := v)
    (c'' := Fin.cons m₀ c) (sumFinOneEquiv s) (η := η₁) (η' := η₁p) (η'' := η₁') isPureTranscendentalExtension_toRatFunc hV₁
    (fun a => by rw [sumFinOneEquiv_inl, Fin.fin_one_eq_zero a]; simp [hi₁X])
    (fun a => by rw [sumFinOneEquiv_inr]) hcc
  have e1 : (fun a => (Fin.cons m₀ c : Fin (s + 1) → ℝ) (sumFinOneEquiv s (Sum.inl a))) = ![m₀] := by
    funext a; rw [sumFinOneEquiv_inl, Fin.fin_one_eq_zero a]; simp
  have e2 : (fun a => (Fin.cons m₀ c : Fin (s + 1) → ℝ) (sumFinOneEquiv s (Sum.inr a))) = c := by
    funext a; rw [sumFinOneEquiv_inr]; simp
  have ei : i₁.comp (toRatFunc k K) = i := AlgHom.ext fun f => hi₁ f
  rw [e1, e2, ei] at hT
  exact (hT h1).1 h2

theorem exists_isUnitIn_mul_mem_of_isGaussExtension (hB : SubalgebraSpectrumProperties k) {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'}
    {R : Subalgebra k K} {R' : Subalgebra k K'} (hG : IsGaussExtension i v c η η') (hloc : IsLocalizationOf R η.R)
    (hiR : ∀ f ∈ R, i f ∈ R') (hvR : ∀ a, v a ∈ R') :
    ∀ f ∈ η'.R, ∃ b ∈ R', Desingularization.LogRegularModels.IsUnitIn η'.R b ∧ f * b ∈ R' := by
  have key : ∀ a ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), ∃ s ∈ R, Desingularization.LogRegularModels.IsUnitIn η.R s ∧ i s * a ∈ R' := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨y, hy, rfl⟩ | ⟨b, rfl⟩
      · obtain ⟨r, hr, s, hs, hsu, rfl⟩ := hloc.2 y hy
        refine ⟨s, hs, hsu, ?_⟩
        have hs0 : i s ≠ 0 := (map_ne_zero_iff _ i.toRingHom.injective).2 hsu.2.1
        rw [map_div₀, mul_div_cancel₀ _ hs0]; exact hiR r hr
      · exact ⟨1, R.one_mem, ExtendedPresentation.isUnitIn_one _, by rw [map_one, one_mul]; exact hvR b⟩
    | algebraMap r =>
      exact ⟨1, R.one_mem, ExtendedPresentation.isUnitIn_one _, by rw [map_one, one_mul]; exact R'.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hsu, hsx⟩ := hx
      obtain ⟨t, ht, htu, hty⟩ := hy
      refine ⟨s * t, R.mul_mem hs ht, ExtendedPresentation.isUnitIn_mul hsu htu, ?_⟩
      rw [map_mul, mul_add]
      have e1 : i s * i t * x = i t * (i s * x) := by ring
      have e2 : i s * i t * y = i s * (i t * y) := by ring
      rw [e1, e2]
      exact R'.add_mem (R'.mul_mem (hiR t ht) hsx) (R'.mul_mem (hiR s hs) hty)
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs, hsu, hsx⟩ := hx
      obtain ⟨t, ht, htu, hty⟩ := hy
      refine ⟨s * t, R.mul_mem hs ht, ExtendedPresentation.isUnitIn_mul hsu htu, ?_⟩
      rw [map_mul]
      have e1 : i s * i t * (x * y) = (i s * x) * (i t * y) := by ring
      rw [e1]; exact R'.mul_mem hsx hty
  have hiu : ∀ s, Desingularization.LogRegularModels.IsUnitIn η.R s → Desingularization.LogRegularModels.IsUnitIn η'.R (i s) := by
    intro s hs
    have hle := hG.2.1.1
    refine ⟨hle (Algebra.subset_adjoin (Or.inl ⟨s, hs.1, rfl⟩)),
      (map_ne_zero_iff _ i.toRingHom.injective).2 hs.2.1, ?_⟩
    rw [← map_inv₀]; exact hle (Algebra.subset_adjoin (Or.inl ⟨_, hs.2.2, rfl⟩))
  intro f hf
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hG.2.1.2 f hf
  obtain ⟨s, hs, hsu, hsa⟩ := key a ha
  obtain ⟨t, ht, htu, htb⟩ := key b hb
  refine ⟨i t * b * i s, R'.mul_mem htb (hiR s hs), ExtendedPresentation.isUnitIn_mul (ExtendedPresentation.isUnitIn_mul (hiu t htu) hbu) (hiu s hsu), ?_⟩
  have hb0 := hbu.2.1
  have e : a / b * (i t * b * i s) = i t * (i s * a) := by field_simp
  rw [e]; exact R'.mul_mem (hiR t ht) hsa

theorem seminormPoint_toFun_prod (w : Desingularization.LogRegularModels.SeminormPoint k K') (hw : w.R = ⊤) {ι : Type} (s : Finset ι) (f : ι → K') :
    w.v (∏ a ∈ s, f a) = ∏ a ∈ s, w.v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.prod_insert hb, PureTranscendentalExtension.toFun_mul w hw, ih]

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
