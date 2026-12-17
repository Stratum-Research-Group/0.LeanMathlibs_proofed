import Mathlib
import Foliation.Curves.GlobalStep.LocalAlgebraStatements

namespace Foliation.Curves.GlobalStep

universe u

theorem kakutaniStoneDensity : KakutaniStoneDensity.{u} := by
  intro L _ _ _ Q hadd hsmul hconst hinf hsep
  have hneg : ∀ f ∈ Q, -f ∈ Q := fun f hf => by simpa using hsmul (-1) f hf
  have hsup : ∀ f ∈ Q, ∀ g ∈ Q, f ⊔ g ∈ Q := by
    intro f hf g hg
    have h : f ⊔ g = -((-f) ⊓ (-g)) := by
      ext x
      simp only [ContinuousMap.sup_apply, ContinuousMap.neg_apply, ContinuousMap.inf_apply]
      rw [← neg_sup, neg_neg]
    rw [h]
    exact hneg _ (hinf _ (hneg _ hf) _ (hneg _ hg))
  have hev1 : Continuous (fun q : (C(L, ℝ) × C(L, ℝ)) × L => q.1.1 q.2) :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  have hev2 : Continuous (fun q : (C(L, ℝ) × C(L, ℝ)) × L => q.1.2 q.2) :=
    continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)
  have hcinf : Continuous (fun p : C(L, ℝ) × C(L, ℝ) => p.1 ⊓ p.2) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hev1.inf hev2)
  have hcsup : Continuous (fun p : C(L, ℝ) × C(L, ℝ) => p.1 ⊔ p.2) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hev1.sup hev2)
  have hCinf : ∀ f ∈ closure Q, ∀ g ∈ closure Q, f ⊓ g ∈ closure Q := fun f hf g hg =>
    map_mem_closure₂ (f := fun a b : C(L, ℝ) => a ⊓ b) hcinf hf hg hinf
  have hCsup : ∀ f ∈ closure Q, ∀ g ∈ closure Q, f ⊔ g ∈ closure Q := fun f hf g hg =>
    map_mem_closure₂ (f := fun a b : C(L, ℝ) => a ⊔ b) hcsup hf hg hsup
  have hCadd : ∀ f ∈ closure Q, ∀ g ∈ closure Q, f + g ∈ closure Q := fun f hf g hg =>
    map_mem_closure₂ (f := fun a b : C(L, ℝ) => a + b) continuous_add hf hg hadd
  have hCsmul : ∀ (r : ℝ), ∀ f ∈ Q, r • f ∈ closure Q := by
    intro r f hf
    exact map_mem_closure (f := fun s : ℝ => s • f) (continuous_id.smul continuous_const)
      (Rat.denseRange_cast r) (by rintro _ ⟨q, rfl⟩; exact hsmul q f hf)
  have hCconst : ∀ r : ℝ, ContinuousMap.const L r ∈ closure Q := by
    intro r
    exact map_mem_closure (f := fun s : ℝ => ContinuousMap.const L s) ContinuousMap.continuous_const'
      (Rat.denseRange_cast r) (by rintro _ ⟨q, rfl⟩; exact hconst q)
  have hstrong : (closure Q).SeparatesPointsStrongly := by
    intro v x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨ContinuousMap.const L (v x), hCconst _, rfl, rfl⟩
    · obtain ⟨f, hf, hfxy⟩ := hsep x y hxy
      have hd : f x - f y ≠ 0 := sub_ne_zero.mpr hfxy
      set c : ℝ := (v x - v y) / (f x - f y) with hc
      refine ⟨c • f + ContinuousMap.const L (v x - c * f x), hCadd _ (hCsmul c f hf) _ (hCconst _), ?_, ?_⟩
      · simp
      · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]
        have : c * (f x - f y) = v x - v y := by rw [hc]; field_simp
        linarith
  have htop := ContinuousMap.sublattice_closure_eq_top (closure Q) ⟨_, hCconst 0⟩ hCinf hCsup hstrong
  rw [closure_closure] at htop
  exact dense_iff_closure_eq.mpr htop

end Foliation.Curves.GlobalStep
