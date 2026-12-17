import Desingularization.WeakFactorization.WallCharts.SmoothnessCriterion
import Desingularization.WeakFactorization.ToricPointConstruction.WeightZeroMonoid
import Desingularization.SemistableReduction.SeriesFamilies.SplitWithOrderUnit
import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroCharacter
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (C : ToricChart k K)

theorem nonempty_weightKer_addEquiv (h1 : ∃ m, C.weight m = 1) : Nonempty (C.weightHom.ker ≃+ (Fin (C.dim - 1) → ℤ)) := by
  classical
  obtain ⟨e, he⟩ := h1
  let f : (Fin C.dim → ℤ) →ₗ[ℤ] ℤ := C.weightHom.toIntLinearMap
  have hf : ∀ x, f x = C.weightHom x := fun _ => rfl
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨z • e, ?_⟩
    have he' : C.weightHom e = 1 := he
    rw [hf, map_zsmul, he', smul_eq_mul, mul_one]
  have hq : Module.finrank ℤ ((Fin C.dim → ℤ) ⧸ LinearMap.ker f) = 1 := by
    rw [(f.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [hq, Module.finrank_fin_fun] at hsum
  have hk : Module.finrank ℤ (LinearMap.ker f) = C.dim - 1 := by omega
  let b := Module.finBasisOfFinrankEq ℤ (LinearMap.ker f) hk
  let φ : C.weightHom.ker ≃+ LinearMap.ker f :=
    { toFun := fun x => ⟨x.1, by rw [LinearMap.mem_ker, hf]; exact AddMonoidHom.mem_ker.1 x.2⟩
      invFun := fun x => ⟨x.1, by rw [AddMonoidHom.mem_ker, ← hf]; exact LinearMap.mem_ker.1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨φ.trans b.equivFun.toAddEquiv⟩

def IsNonunitIndex : Fin C.dim → Prop := fun j => (j : ℕ) < C.numPolynomialCoords

def kernelCone {r : ℕ} (ψ : C.weightHom.ker ≃+ (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) :=
  ((Desingularization.WeakFactorization.ToricPointConstruction.weightZeroMonoid (IsNonunitIndex C) C.weightHom).comap C.weightHom.ker.subtype).map ψ.toAddMonoidHom

variable {C}
variable {r : ℕ} (ψ : C.weightHom.ker ≃+ (Fin r → ℤ))

theorem mem_kernelCone_iff (a : Fin r → ℤ) : a ∈ kernelCone C ψ ↔ ((ψ.symm a : C.weightHom.ker) : Fin C.dim → ℤ) ∈ C.exponentCone := by
  rw [kernelCone, AddSubmonoid.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx1, -⟩ : (x : Fin C.dim → ℤ) ∈ ToricPointConstruction.nonnegOn (IsNonunitIndex C) ∧
        C.weightHom x = 0 := hx
    rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    exact hx1
  · intro h
    have hm : ((ψ.symm a : C.weightHom.ker) : Fin C.dim → ℤ) ∈
        ToricPointConstruction.nonnegOn (IsNonunitIndex C) ∧ C.weightHom (ψ.symm a) = 0 :=
      ⟨h, AddMonoidHom.mem_ker.1 (ψ.symm a).2⟩
    refine ⟨ψ.symm a, hm, ?_⟩
    rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

theorem kernelCone_fg : (kernelCone C ψ).FG := by
  classical
  let g : (Fin r → ℤ) → (Fin C.dim → ℤ) := fun a => ((ψ.symm a : C.weightHom.ker) : Fin C.dim → ℤ)
  have g_sub : ∀ a b, g (a - b) = g a - g b := fun a b => by simp [g, map_sub]
  have g_zero : g 0 = 0 := by simp [g]
  have g_inj : Function.Injective g := fun a b h => ψ.symm.injective (Subtype.ext h)
  have hmem : ∀ a, a ∈ kernelCone C ψ ↔ ∀ j : Fin C.dim, (j : ℕ) < C.numPolynomialCoords → 0 ≤ g a j :=
    fun a => mem_kernelCone_iff ψ a
  let ν : (Fin r → ℤ) → (Fin (C.dim + C.dim) → ℕ) := fun a =>
    Fin.append (fun i => (g a i).toNat) (fun i => (-(g a i)).toNat)
  let A : Set (Fin (C.dim + C.dim) → ℕ) := ν '' {a | a ∈ kernelCone C ψ ∧ a ≠ 0}
  obtain ⟨T, hTA, hT⟩ := ToricPointConstruction.dickson_lemma A
  let pick : (Fin (C.dim + C.dim) → ℕ) → (Fin r → ℤ) := fun t =>
    if h : t ∈ A then Classical.choose h else 0
  have pick_spec : ∀ t ∈ A, (pick t ∈ kernelCone C ψ ∧ pick t ≠ 0) ∧ ν (pick t) = t := by
    intro t ht
    simp only [pick, dif_pos ht]
    exact Classical.choose_spec ht
  let G := T.image pick
  refine (AddSubmonoid.fg_iff _).2 ⟨↑G, le_antisymm ?_ ?_, G.finite_toSet⟩ <;> dsimp only [G]
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact (pick_spec t (hTA ht)).1.1
  · have key : ∀ s : ℕ, ∀ a, a ∈ kernelCone C ψ → ∑ k, ν a k = s →
        a ∈ AddSubmonoid.closure (↑(T.image pick) : Set (Fin r → ℤ)) := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro a ha hs
        by_cases h0 : a = 0
        · rw [h0]; exact zero_mem _
        have haA : ν a ∈ A := ⟨a, ⟨ha, h0⟩, rfl⟩
        obtain ⟨t, ht, hta⟩ := hT (ν a) haA
        obtain ⟨⟨hbK, hb0⟩, hbt⟩ := pick_spec t (hTA ht)
        have hmemb : pick t ∈ AddSubmonoid.closure (↑(T.image pick) : Set (Fin r → ℤ)) :=
          AddSubmonoid.subset_closure (by rw [Finset.coe_image]; exact ⟨t, ht, rfl⟩)
        generalize pick t = b at hbK hb0 hbt hmemb
        subst hbt
        have hcoord : ∀ i : Fin C.dim,
            (g b i).toNat ≤ (g a i).toNat ∧ (-(g b i)).toNat ≤ (-(g a i)).toNat := by
          intro i
          have h1 := hta (Fin.castAdd C.dim i)
          have h2 := hta (Fin.natAdd C.dim i)
          simp only [ν, Fin.append_left, Fin.append_right] at h1 h2
          exact ⟨h1, h2⟩
        have hab : a - b ∈ kernelCone C ψ := by
          have ha' := (hmem a).1 ha
          have hb' := (hmem b).1 hbK
          refine (hmem (a - b)).2 fun j hj => ?_
          have h1 := hcoord j
          have h2 := ha' j hj
          have h3 := hb' j hj
          rw [g_sub, Pi.sub_apply]
          omega
        have hν : ∀ k, ν (a - b) k + ν b k = ν a k := by
          intro k
          refine Fin.addCases (motive := fun k => ν (a - b) k + ν b k = ν a k) (fun i => ?_)
            (fun i => ?_) k
          · simp only [ν, Fin.append_left, g_sub, Pi.sub_apply]
            have := hcoord i
            omega
          · simp only [ν, Fin.append_right, g_sub, Pi.sub_apply]
            have := hcoord i
            omega
        have hbpos : 0 < ∑ k, ν b k := by
          rw [Nat.pos_iff_ne_zero]
          intro hsum
          rw [Finset.sum_eq_zero_iff] at hsum
          apply hb0
          apply g_inj
          funext i
          have h1 := hsum (Fin.castAdd C.dim i) (Finset.mem_univ _)
          have h2 := hsum (Fin.natAdd C.dim i) (Finset.mem_univ _)
          simp only [ν, Fin.append_left, Fin.append_right] at h1 h2
          rw [g_zero, Pi.zero_apply]
          omega
        have hsum : ∑ k, ν (a - b) k + ∑ k, ν b k = ∑ k, ν a k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun k _ => hν k)
        have hlt : ∑ k, ν (a - b) k < s := by omega
        have h1 := ih _ hlt (a - b) hab rfl
        have h2 := add_mem h1 hmemb
        rwa [sub_add_cancel] at h2
    intro a ha
    exact key _ a ha rfl

theorem kernelCone_saturated : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ kernelCone C ψ → a ∈ kernelCone C ψ := by
  intro a n hn h
  rw [mem_kernelCone_iff] at h ⊢
  simp only [ToricChart.exponentCone] at h ⊢
  intro j hj
  have hj' : 0 ≤ ((n • ψ.symm a : C.weightHom.ker) : Fin C.dim → ℤ) j := by
    rw [← map_nsmul]
    exact h j hj
  rw [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul] at hj'
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  by_contra hc
  have hc' := lt_of_not_ge hc
  nlinarith

theorem exists_nat_nonneg_add_mul {a : Fin C.dim → ℤ} (ha : ∀ i : Fin C.dim, (i : ℕ) < C.numPolynomialCoords → 0 < a i) (m : Fin C.dim → ℤ) :
    ∃ N : ℕ, ∀ i : Fin C.dim, (i : ℕ) < C.numPolynomialCoords → 0 ≤ (N : ℤ) * a i + m i := by
  refine ⟨∑ j, (m j).natAbs, fun i hi => ?_⟩
  have h1 : (m i).natAbs ≤ ∑ j, (m j).natAbs :=
    Finset.single_le_sum (f := fun j => (m j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 := ha i hi
  have h3 : ((m i).natAbs : ℤ) ≤ ((∑ j, (m j).natAbs : ℕ) : ℤ) := by exact_mod_cast h1
  have h4 : -(m i) ≤ ((m i).natAbs : ℤ) := by omega
  have h5 : (0 : ℤ) ≤ ((∑ j, (m j).natAbs : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

end Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts
