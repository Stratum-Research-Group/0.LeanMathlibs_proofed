import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RationalFunctionTower
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {ι : Type*} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem sum_eq_add_sum_filter_ne [DecidableEq ι] (s : Finset ι) (g : ι → M) (a : ι) (hga : a ∉ s → g a = 0) :
    ∑ x ∈ s, g x = g a + ∑ x ∈ s.filter (fun x => x ≠ a), g x := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun x => x = a)]
  congr 1
  rw [Finset.sum_filter, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hga h).symm
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Field K'] [Field K''] [Algebra k K] [Algebra k K']
  [Algebra k K''] [Algebra K K'] [Algebra K' K''] [Algebra K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem map_mem_piece_of_adjoin_eq_top {n m : ℕ} (G' : TorusGrading k K' n) (G'' : TorusGrading k K'' m) (φ : (Fin n → ℤ) →+ (Fin m → ℤ))
    (v : Fin n → K') (hgen : IntermediateField.adjoin K (Set.range v) = ⊤)
    (h0' : ∀ c : K, algebraMap K K' c ∈ G'.pc 0) (h0'' : ∀ c : K, algebraMap K K'' c ∈ G''.pc 0)
    (hv' : ∀ j, v j ∈ G'.pc (Pi.single j 1)) (hv'' : ∀ j, algebraMap K' K'' (v j) ∈ G''.pc (φ (Pi.single j 1))) :
    ∀ l f, f ∈ G'.pc l → algebraMap K' K'' f ∈ G''.pc (φ l) := by
  classical
  intro l f hf
  let N : (Fin n → ℤ) → Submodule k K' := fun d =>
    G'.pc d ⊓ (G''.pc (φ d)).comap (IsScalarTower.toAlgHom k K' K'').toLinearMap
  have memN : ∀ d x, x ∈ N d ↔ x ∈ G'.pc d ∧ algebraMap K' K'' x ∈ G''.pc (φ d) := by
    intro d x
    simp only [N, Submodule.mem_inf, Submodule.mem_comap, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom']
  have mulN : ∀ d e x y, x ∈ N d → y ∈ N e → x * y ∈ N (d + e) := by
    intro d e x y hx hy
    rw [memN] at hx hy ⊢
    refine ⟨G'.mul d e x y hx.1 hy.1, ?_⟩
    rw [map_mul, map_add]
    exact G''.mul _ _ _ _ hx.2 hy.2
  have mulS : ∀ x y, x ∈ ⨆ d, N d → y ∈ ⨆ d, N d → x * y ∈ ⨆ d, N d := by
    intro x y hx hy
    refine Submodule.iSup_induction N (motive := fun x => x * y ∈ ⨆ d, N d) hx ?_ (by simp) ?_
    · intro d x hx
      refine Submodule.iSup_induction N (motive := fun y => x * y ∈ ⨆ d, N d) hy ?_ (by simp) ?_
      · intro e y hy
        exact Submodule.mem_iSup_of_mem (d + e) (mulN d e x y hx hy)
      · intro y₁ y₂ h₁ h₂
        rw [mul_add]
        exact Submodule.add_mem _ h₁ h₂
    · intro x₁ x₂ h₁ h₂
      rw [add_mul]
      exact Submodule.add_mem _ h₁ h₂
  have hA : ∀ x ∈ Algebra.adjoin K (Set.range v), x ∈ ⨆ d, N d := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem (Pi.single j 1) ((memN _ _).2 ⟨hv' j, hv'' j⟩)
    | algebraMap r =>
      refine Submodule.mem_iSup_of_mem 0 ((memN _ _).2 ⟨h0' r, ?_⟩)
      rw [φ.map_zero, ← IsScalarTower.algebraMap_apply]
      exact h0'' r
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy => exact mulS x y hx hy
  have hf' : f ∈ IntermediateField.adjoin K (Set.range v) := by rw [hgen]; trivial
  obtain ⟨P, hP, Q, hQ, hfPQ⟩ := IntermediateField.mem_adjoin_iff_div.1 hf'
  by_cases hQ0 : Q = 0
  · rw [hfPQ, hQ0, div_zero, map_zero]
    exact (G''.pc (φ l)).zero_mem
  obtain ⟨q, hqN, hqs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hA Q hQ)
  obtain ⟨pp, hpN, hps⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hA P hP)
  have hQsum : Q = ∑ d ∈ q.support, q d := hqs.symm
  have hPsum : P = ∑ e ∈ pp.support, pp e := hps.symm
  obtain ⟨d₀, hd₀⟩ : q.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    apply hQ0
    rw [hQsum]
    simp
  have hq0 : q d₀ ≠ 0 := Finsupp.mem_support_iff.1 hd₀
  have hfQ : f * Q = P := by rw [hfPQ]; exact div_mul_cancel₀ P hQ0
  have e1 : f * Q = f * q d₀ + ∑ d ∈ q.support.filter (fun d => d ≠ d₀), f * q d := by
    rw [hQsum, Finset.mul_sum]
    exact sum_eq_add_sum_filter_ne _ (fun d => f * q d) d₀ (fun h => absurd hd₀ h)
  have e2 : P = pp (l + d₀) + ∑ e ∈ pp.support.filter (fun e => e ≠ l + d₀), pp e := by
    rw [hPsum]
    exact sum_eq_add_sum_filter_ne _ (fun e => pp e) (l + d₀) (fun h => Finsupp.notMem_support_iff.1 h)
  set D := f * q d₀ - pp (l + d₀) with hD
  have hD1 : D ∈ G'.pc (l + d₀) :=
    Submodule.sub_mem _ (G'.mul l d₀ f (q d₀) hf ((memN _ _).1 (hqN d₀)).1) ((memN _ _).1 (hpN _)).1
  have hD2 : D ∈ ⨆ (e) (_ : e ≠ l + d₀), G'.pc e := by
    have hDe : D = ∑ e ∈ pp.support.filter (fun e => e ≠ l + d₀), pp e -
        ∑ d ∈ q.support.filter (fun d => d ≠ d₀), f * q d := by
      rw [hD]
      have h3 := e1.symm.trans (hfQ.trans e2)
      linear_combination h3
    rw [hDe]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun e he => ?_) (Submodule.sum_mem _ fun d hd => ?_)
    · have hne := (Finset.mem_filter.1 he).2
      exact Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem hne ((memN _ _).1 (hpN e)).1)
    · have hne : l + d ≠ l + d₀ := fun h => (Finset.mem_filter.1 hd).2 (add_left_cancel h)
      exact Submodule.mem_iSup_of_mem (l + d) (Submodule.mem_iSup_of_mem hne
        (G'.mul l d f (q d) hf ((memN _ _).1 (hqN d)).1))
  have hD0 : D = 0 := (Submodule.disjoint_def.1 (G'.indep (l + d₀))) D hD1 hD2
  have hfeq : f = pp (l + d₀) / q d₀ := by
    rw [eq_div_iff hq0]
    rw [hD] at hD0
    exact sub_eq_zero.1 hD0
  rw [hfeq, div_eq_mul_inv, map_mul, map_inv₀]
  have hfin := G''.mul _ _ _ _ ((memN _ _).1 (hpN (l + d₀))).2 (G''.inv _ _ ((memN _ _).1 (hqN d₀)).2)
  rwa [map_add, add_neg_cancel_right] at hfin
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
