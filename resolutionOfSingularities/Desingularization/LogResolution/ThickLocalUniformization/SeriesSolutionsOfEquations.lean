import Desingularization.LogResolution.ThickLocalUniformization.SeriesLimitTaylorEstimate
open MvPolynomial Filter Topology Matrix


namespace Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

universe u

section
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
  {C : Type*} [CommRing C] (J : Ideal C) (ι : A →+* C)

def seriesCoeff (P : ImplicitPresentation κ I) (l : Fin P.r) : (Fin (P.n l) →₀ ℕ) → C := fun d => ι (algebraMap κ A (P.φ l d))

noncomputable def extendedValues [IsPrecomplete J C] (P : ImplicitPresentation κ I) (y : Fin P.m → C) : Fin P.m ⊕ Fin P.r → C :=
  Sum.elim y fun l => seriesLimit J (seriesCoeff ι P l) (fun i => y (P.arg l i))

theorem exists_eval₂_equations_eq_zero [IsAdicComplete J C] (hι : ∀ a ∈ I, ι a ∈ J) (P : ImplicitPresentation κ I) :
    ∃ y : Fin P.m → C, (∀ a, y a - ι (P.y₀ a) ∈ J) ∧ ∀ j, eval₂ ι (extendedValues J ι P y) (P.G j) = 0 := by
  classical
  obtain ⟨u, hu⟩ := P.hJ
  set bA : Fin P.m ⊕ Fin P.r → A := Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) with hbA
  set b : Fin P.m ⊕ Fin P.r → C := ι ∘ bA with hb
  have hev : ∀ p : MvPolynomial (Fin P.m ⊕ Fin P.r) A, ι (aeval bA p) = eval₂ ι b p := by
    intro p; rw [aeval_def, eval₂_comp_left]; simp [hb]
  set x : (Fin P.m → C) → ∀ l, Fin (P.n l) → C :=
    fun w l i => ι (P.y₀ (P.arg l i)) + w (P.arg l i) with hxdef
  set δ : (Fin P.m → C) → Fin P.m ⊕ Fin P.r → C :=
    fun w => Sum.elim w fun l => seriesLimit J (seriesCoeff ι P l) (x w l) - seriesCoeff ι P l 0 with hδdef
  have hx : ∀ w, (∀ a, w a ∈ J) → ∀ l i, x w l i ∈ J :=
    fun w hw l i => add_mem (hι _ (P.harg l i)) (hw _)
  have hδ : ∀ w, (∀ a, w a ∈ J) → ∀ v, δ w v ∈ J := by
    intro w hw v
    cases v with
    | inl a => exact hw a
    | inr l => exact seriesLimit_sub_const_mem J _ _ (hx w hw l)
  have hvals : ∀ w, extendedValues J ι P (fun a => ι (P.y₀ a) + w a) = b + δ w := by
    intro w; funext v
    cases v with
    | inl a => simp [extendedValues, hb, hδdef, hbA]
    | inr l => simp [extendedValues, hb, hδdef, hbA, seriesCoeff, hxdef]
  set M0 : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun (j a : Fin P.m) =>
      aeval bA (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval bA (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0
    with hM0
  obtain ⟨w, hwJ, hHw⟩ := exists_eq_zero_of_isUnit_det_mod J (fun w j => eval₂ ι (b + δ w) (P.G j)) (ι.mapMatrix M0) (ι u)
    (by
      have : ι (u * M0.det - 1) ∈ J := hι _ hu
      rwa [map_sub, map_mul, map_one, RingHom.map_det] at this)
    (by
      intro j
      have h1 := (hasTaylorEstimate (J := J) (f := ι) (b := b) (P.G j)).eval₂_add_sub_eval₂_mem (δ 0) (hδ 0 fun _ => J.zero_mem)
      have h2 : eval₂ ι b (P.G j) ∈ J := by rw [← hev]; exact hι _ (P.hG j)
      have e : eval₂ ι (b + δ 0) (P.G j) =
          (eval₂ ι (b + δ 0) (P.G j) - eval₂ ι b (P.G j)) + eval₂ ι b (P.G j) := by ring
      rw [e]; exact add_mem h1 h2)
    (by
      intro n w w' hw hw' hd j
      show eval₂ ι (b + δ w) (P.G j) - (ι.mapMatrix M0 *ᵥ w) j -
        (eval₂ ι (b + δ w') (P.G j) - (ι.mapMatrix M0 *ᵥ w') j) ∈ J ^ (n + 1)
      have hxd : ∀ l i, x w l i - x w' l i = w (P.arg l i) - w' (P.arg l i) := by
        intro l i; simp only [hxdef]; ring
      have hS : ∀ l, seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l) -
          ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i) ∈ J ^ (n + 1) := fun l =>
        seriesLimit_sub_sub_linear_mem_pow J (seriesCoeff ι P l) (x w l) (x w' l) (hx w hw l) (hx w' hw' l) n
          (fun i => by rw [hxd]; exact hd _)
      have T1 := hasTaylorEstimate (J := J) (f := ι) (b := b) (P.G j) n (δ w) (δ w') (hδ w hw) (hδ w' hw')
        (fun v => by
          cases v with
          | inl a => simpa [hδdef] using hd a
          | inr l =>
            simp only [hδdef, Sum.elim_inr]
            have e : seriesLimit J (seriesCoeff ι P l) (x w l) - seriesCoeff ι P l 0 - (seriesLimit J (seriesCoeff ι P l) (x w' l) - seriesCoeff ι P l 0) =
                (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l) -
                  ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) +
                ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i) := by ring
            rw [e]
            exact add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) (hS l))
              (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (by rw [hxd]; exact hd _)))
      have key1 : ∑ v, eval₂ ι b (pderiv v (P.G j)) * (δ w v - δ w' v) =
          ∑ a, eval₂ ι b (pderiv (Sum.inl a) (P.G j)) * (w a - w' a) +
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l)) := by
        rw [Fintype.sum_sum_type]
        simp only [hδdef, Sum.elim_inl, Sum.elim_inr]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      have hMa : ∀ a, ι (M0 j a) = eval₂ ι b (pderiv (Sum.inl a) (P.G j)) +
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            ∑ i, if P.arg l i = a then seriesCoeff ι P l (Finsupp.single i 1) else 0 := by
        intro a
        simp only [hM0, Matrix.of_apply, map_add, map_sum, map_mul, hev, apply_ite ι, map_zero, seriesCoeff]
      have key2 : (ι.mapMatrix M0 *ᵥ w) j - (ι.mapMatrix M0 *ᵥ w') j =
          ∑ a, eval₂ ι b (pderiv (Sum.inl a) (P.G j)) * (w a - w' a) +
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (w (P.arg l i) - w' (P.arg l i)) := by
        rw [← Pi.sub_apply (ι.mapMatrix M0 *ᵥ w), ← Matrix.mulVec_sub]
        have e0 : (ι.mapMatrix M0 *ᵥ (w - w')) j = ∑ a, ι (M0 j a) * (w a - w' a) := by
          simp [Matrix.mulVec, dotProduct]
        rw [e0, Finset.sum_congr rfl (fun a _ => by rw [hMa a])]
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_ite, ite_mul, Finset.sum_ite_eq, mul_assoc]
      have eS : ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l) -
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) =
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l)) -
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (w (P.arg l i) - w' (P.arg l i)) := by
        simp only [hxd, mul_sub, Finset.sum_sub_distrib]
      have e : eval₂ ι (b + δ w) (P.G j) - (ι.mapMatrix M0 *ᵥ w) j -
          (eval₂ ι (b + δ w') (P.G j) - (ι.mapMatrix M0 *ᵥ w') j) =
          (eval₂ ι (b + δ w) (P.G j) - eval₂ ι (b + δ w') (P.G j) -
            ∑ v, eval₂ ι b (pderiv v (P.G j)) * (δ w v - δ w' v)) +
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l) -
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) := by
        linear_combination key1 - key2 - eS
      rw [e]
      exact add_mem T1 (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hS l)))
  refine ⟨fun a => ι (P.y₀ a) + w a, fun a => by simpa using hwJ a, fun j => ?_⟩
  rw [hvals]; exact congrFun hHw j

end

end Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits
