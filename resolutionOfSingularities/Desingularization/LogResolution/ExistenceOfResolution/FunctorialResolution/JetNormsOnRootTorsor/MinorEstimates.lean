import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.MinorEstimates
open NNReal Matrix

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.det_mul_eq_sum_minors {R : Type*} [CommRing R] {m N : ℕ} (A : Matrix (Fin m) (Fin N) R)
    (C : Matrix (Fin N) (Fin m) R) :
    (A * C).det = ∑ f : Fin m → Fin N, (∏ i, C (f i) i) * (A.submatrix id f).det := by
  have h1 : ∀ σ : Equiv.Perm (Fin m), (∏ i, ∑ k, A (σ i) k * C k i) =
      ∑ f : Fin m → Fin N, ∏ i, (A (σ i) (f i) * C (f i) i) := fun σ => by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ 0 = 0 := by
  refine le_antisymm ?_ (zero_le)
  have h0 : (0 : O) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.normSet ξ (0 : WittVector p O) :=
    show (0 : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p (0 : O), ξ} : Set (WittVector p O)) from
      Ideal.zero_mem _
  simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_of_mem V h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_sum_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {ι : Type*} (s : Finset ι) (f : ι → WittVector p O)
    (b : ℝ≥0) (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f i) ≤ b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_add_le V ξ _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_strictMono_comp_perm_of_injective {c n : ℕ} (f : Fin c → Fin n) (hf : Function.Injective f) :
    ∃ (g : Fin c → Fin n) (σ : Equiv.Perm (Fin c)), StrictMono g ∧ f = g ∘ σ := by
  classical
  set s := Finset.univ.image f with hsdef
  have hs : s.card = c := by rw [Finset.card_image_of_injective _ hf]; simp
  let e := s.orderIsoOfFin hs
  let σf : Fin c → Fin c := fun i => e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hσ : Function.Injective σf := by
    intro i i' h
    apply hf
    have := congrArg (fun k => ((e k : s) : Fin n)) h
    simpa [σf] using this
  have hbij : Function.Bijective σf := (Finite.injective_iff_bijective).mp hσ
  refine ⟨s.orderEmbOfFin hs, Equiv.ofBijective σf hbij, (s.orderEmbOfFin hs).strictMono, ?_⟩
  funext i
  simp only [Function.comp_apply, Equiv.ofBijective_apply, σf]
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp [e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_minor_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {c n : ℕ} (M : Matrix (Fin c) (Fin n) (WittVector p O))
    (b : ℝ≥0)
    (hb : ∀ g : Fin c → Fin n, StrictMono g → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (M.submatrix id g).det ≤ b) (f : Fin c → Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (M.submatrix id f).det ≤ b := by
  by_cases hf : Function.Injective f
  · obtain ⟨g, σ, hg, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_strictMono_comp_perm_of_injective f hf
    have : M.submatrix id (g ∘ σ) = (M.submatrix id g).submatrix id σ := rfl
    rw [this, Matrix.det_permute']
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le V ξ _ _).trans (hb g hg)
  · simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, i', he, hne⟩ := hf
    rw [Matrix.det_zero_of_column_eq hne (fun k => by simp [he]), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_zero]
    exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_minor_mul_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {c n n' : ℕ}
    (M : Matrix (Fin c) (Fin n) (WittVector p O))
    (B : Matrix (Fin n) (Fin n') (WittVector p O)) (b : ℝ≥0)
    (hb : ∀ g : Fin c → Fin n, StrictMono g → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (M.submatrix id g).det ≤ b) (f' : Fin c → Fin n') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ((M * B).submatrix id f').det ≤ b := by
  have e : (M * B).submatrix id f' = M * B.submatrix id f' := by
    ext a k
    simp [Matrix.mul_apply]
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.det_mul_eq_sum_minors]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_sum_le V ξ _ _ b fun f _ => ?_
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le V ξ _ _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_minor_le V ξ M b hb f)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.MinorEstimates
