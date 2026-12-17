import Desingularization.SemistableReduction.SeriesFamilies.CubeTorusExpand
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeLogSubmersiveLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  unfold laurentMonomial
  simp

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  have h := laurentMonomial_add e (-a) a
  rw [neg_add_cancel, laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (l : Fin r) : laurentMonomial e (Pi.single l 1) = (e l : K) := by
  unfold laurentMonomial
  rw [Fintype.prod_eq_single l (fun a ha => by simp [ha])]
  simp

theorem spanIn_subset_of_subset (R : Subalgebra k K) {X : Set K} (hX : X ⊆ R) : Desingularization.LogRegularModels.spanIn R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem a.2 hx

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {m} ↔ ∃ r ∈ R, x = r * m := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_mono_of_pow_mem_spanIn_singleton {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {G m : K} (hπ : π R = Desingularization.LogRegularModels.spanIn R {G}) (hG : G ∈ R)
    (hm : m ∈ R) (hm0 : m ≠ 0) (n : ℕ) (hn : G ^ n ∈ Desingularization.LogRegularModels.spanIn R {m}) : m ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨hm, hm0, fun f hf => ?_⟩
  rw [hπ, mem_spanIn_singleton_iff] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton_iff.mp hn
  refine ⟨R.mul_mem hr hG, n, mem_spanIn_singleton_iff.mpr ⟨r ^ n * s, R.mul_mem (R.pow_mem hr n) hs, ?_⟩⟩
  rw [mul_pow, hs']
  ring

theorem exists_sub_eq_of_mem_closure {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (x : Fin r → ℤ)
    (hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ))) : ∃ b ∈ Q, ∃ b' ∈ Q, x = b - b' := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, b', hb', rfl⟩ := hx
    obtain ⟨c, hc, c', hc', rfl⟩ := hy
    exact ⟨b + c, Q.add_mem hb hc, b' + c', Q.add_mem hb' hc', by abel⟩
  | neg x _ hx =>
    obtain ⟨b, hb, b', hb', rfl⟩ := hx
    exact ⟨b', hb', b, hb, by abel⟩

theorem hasCoeffsIn_composeList_singleton (q : LocalPresentation k K) (S : Set K) (h0 : (0 : K) ∈ S) (f : K) (hf : HasCoeffsIn S (q.τ f)) :
    HasCoeffsIn S ((composeList [q]).τ f) := by
  have key : ∀ d' : Fin q.N ⊕ Empty →₀ ℕ,
      coeff d' (compExpand q.τ (fun f => (C f : MvPowerSeries Empty K)) f) ∈ S := by
    intro d'
    rw [coeff_compExpand, MvPowerSeries.coeff_C]
    split_ifs
    · exact hf _
    · rw [map_zero, map_zero]
      exact h0
  exact key

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_mono_of_map_le (i : K →ₐ[k] K') {π : Desingularization.LogRegularModels.IdealSheaf k K} {π' : Desingularization.LogRegularModels.IdealSheaf k K'} {R : Subalgebra k K} {R' : Subalgebra k K'}
    {g m : K} (hπ : π R = Desingularization.LogRegularModels.spanIn R {g}) (hπ' : π' R' = Desingularization.LogRegularModels.spanIn R' {i g}) (hle : R.map i ≤ R') (hg : g ∈ R)
    (hm : m ∈ Desingularization.LogRegularModels.monomials π R) : i m ∈ Desingularization.LogRegularModels.monomials π' R' := by
  have hgπ : g ∈ π R := by
    rw [hπ]
    exact Submodule.subset_span rfl
  obtain ⟨-, n, hn⟩ := hm.2.2 hgπ
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton_iff.mp hn
  refine mem_mono_of_pow_mem_spanIn_singleton hπ' (hle ⟨g, hg, rfl⟩) (hle ⟨m, hm.1, rfl⟩) ?_ n
    (mem_spanIn_singleton_iff.mpr ⟨i s, hle ⟨s, hs, rfl⟩, by rw [← map_pow, hs', map_mul]⟩)
  intro h0
  exact hm.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

end

end Desingularization.SemistableReduction.BallFamilies.CubeLogSubmersiveLifts
