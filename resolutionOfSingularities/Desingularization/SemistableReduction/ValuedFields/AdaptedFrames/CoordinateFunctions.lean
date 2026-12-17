import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrderedMonomials
open Module Submodule

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo

noncomputable section
variable {E : Type*} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

def coordinate {F : Type*} (i : F) : (F → ZMod p) → E := fun t => ZMod.castHom (dvd_refl p) E (t i)

theorem coordinate_pow {F : Type*} (i : F) : coordinate (E := E) p i ^ p = coordinate p i := by
  funext t
  simp only [coordinate, Pi.pow_apply, ← map_pow, ZMod.pow_card]

def difference {F : Type*} [Fintype F] (a : F → ZMod p) : (F → ZMod p) → E :=
  ∏ i, (1 - (coordinate p i - algebraMap E _ (ZMod.castHom (dvd_refl p) E (a i))) ^ (p - 1))

theorem delta_apply {F : Type*} [Fintype F] [DecidableEq F] (a t : F → ZMod p) :
    difference (E := E) p a t = if t = a then 1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  simp only [difference, Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply, coordinate, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun i _ => ?_
    rw [sub_self, zero_pow (by omega), sub_zero]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ a i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [← map_sub, ← map_pow, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 hi), map_one, sub_self]

theorem algebraicIndependent_coordinates {F : Type*} [Fintype F] [DecidableEq F] : LinearIndependent E (coordinate (E := E) p (F := F)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrFun hc (Pi.single i 1)
  simp only [Finset.sum_apply, Pi.smul_apply, coordinate, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, mul_zero])
    (by simp)] at this
  simpa using this

theorem adjoin_coordinates_eq_top {F : Type*} [Fintype F] [DecidableEq F] :
    Algebra.adjoin E (span E (Set.range (coordinate (E := E) p (F := F))) : Set ((F → ZMod p) → E)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  have hsub : ∀ i : F, coordinate (E := E) p i ∈
      Algebra.adjoin E (span E (Set.range (coordinate (E := E) p (F := F))) : Set ((F → ZMod p) → E)) :=
    fun i => Algebra.subset_adjoin (subset_span ⟨i, rfl⟩)
  have hd : ∀ a, difference (E := E) p a ∈
      Algebra.adjoin E (span E (Set.range (coordinate (E := E) p (F := F))) : Set ((F → ZMod p) → E)) := by
    intro a
    refine Subalgebra.prod_mem _ fun i _ => Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.pow_mem _
      (Subalgebra.sub_mem _ (hsub i) (Subalgebra.algebraMap_mem _ _)) _)
  have hf : f = ∑ a, f a • difference (E := E) p a := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, delta_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  rw [hf]
  exact Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (hd a) _

theorem orderedMonomials_group {G : Type*} [AddCommGroup G] {s : ℕ} (α : Fin s → (G →+ E))
    (hα : LinearIndependent E (fun j => ⇑(α j))) : LinearIndependent E (baseMonomial p (fun j => ⇑(α j))) := by
  classical
  have h1p : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  let fl : G → (Fin s → E) →ₗ[E] E := fun g => ∑ j, (α j g) • LinearMap.proj j
  have hfl : ∀ g c, fl g c = ∑ j, c j * α j g := by
    intro g c; simp [fl, mul_comm]
  obtain ⟨F, hF⟩ := exists_finset_separating fl (fun c hc => by
    have h0 : ∑ j, c j • ⇑(α j) = 0 := by
      funext g
      have := hc g
      rw [hfl] at this
      simpa [Finset.sum_apply] using this
    funext j
    exact Fintype.linearIndependent_iff.1 hα c h0 j)
  let ι : (F → ZMod p) → G := fun t => ∑ i : F, (t i).val • (i : G)
  let β : Fin s → ((F → ZMod p) → E) := fun j => fun t => α j (ι t)
  have hβV : ∀ j, β j ∈ span E (Set.range (coordinate (E := E) p (F := F))) := by
    intro j
    have : β j = ∑ i : F, (α j i) • coordinate (E := E) p i := by
      funext t
      simp only [β, ι, map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply, coordinate, smul_eq_mul, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ZMod.castHom_apply, ZMod.natCast_val, mul_comm]
    rw [this]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hβi : LinearIndependent E β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∀ i ∈ F, fl i c = 0 := by
      intro i hi
      have := congrFun hc (Pi.single ⟨i, hi⟩ 1)
      have hι : ι (Pi.single ⟨i, hi⟩ 1) = i := by
        simp only [ι]
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ZMod.val_zero, zero_smul])
          (by simp)]
        rw [Pi.single_eq_same, ZMod.val_one, one_smul]
      simp only [Finset.sum_apply, Pi.smul_apply, β, hι, smul_eq_mul, Pi.zero_apply] at this
      rw [hfl]; exact this
    exact fun j => congrFun (hF c h0) j
  have hVp : ∀ x ∈ span E (Set.range (coordinate (E := E) p (F := F))),
      x ^ p ∈ span E (Set.range (coordinate (E := E) p (F := F))) := by
    intro x hx
    have := pow_mem_span_image p hx
    rwa [← Set.range_comp, show (fun y => y ^ p) ∘ coordinate (E := E) p (F := F) = coordinate p from
      funext (coordinate_pow p)] at this
  have hdim : finrank E ((F → ZMod p) → E) = p ^ finrank E (span E (Set.range (coordinate (E := E) p (F := F)))) := by
    rw [finrank_span_eq_card (algebraicIndependent_coordinates p), Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card]
  have hb := orderedMonomials_model p _ hVp (adjoin_coordinates_eq_top p) hdim β hβV hβi
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc k
  apply hb c
  funext t
  have := congrFun hc (ι t)
  simpa [baseMonomial, Finset.sum_apply, Finset.prod_apply, β] using this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo
