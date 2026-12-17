import Desingularization.LogResolution.ThickLocalUniformization.DualNumberEntryEquations
open MvPolynomial Matrix

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] {n : ℕ}
  {κ : Type u} [Field κ] [Algebra κ A] [Algebra κ E] [IsScalarTower κ A E] {I : Ideal A}
  (b : Module.Basis (Fin n) A E) (p : ImplicitPresentation κ (I.map (algebraMap A E)))

noncomputable def restrictedInitialValue : RestrictedUnknowns p n → A :=
  Sum.elim (fun x => b.repr (p.y₀ x.1) x.2) fun x => entryLinearForm b p (RingHom.id A) (fun x => b.repr (p.y₀ x.1) x.2) x.1 x.2

abbrev restrictedArity (x : SeriesEntryIndex p n) : ℕ := numEntries p n x.1
def restrictedArgument (x : SeriesEntryIndex p n) (q : Fin (restrictedArity p x)) : RestrictedUnknowns p n := Sum.inr ⟨x.1, q⟩
noncomputable def restrictedSeries (x : SeriesEntryIndex p n) : MvPowerSeries (Fin (restrictedArity p x)) κ := matrixEntrySeries (entryEquivFin p n x.1) (p.φ x.1) x.2.1 x.2.2

theorem originalValues_restrictedInitialValue : originalValues b p (RingHom.id E) (algebraMap A E ∘ Sum.elim (restrictedInitialValue b p) fun l => algebraMap κ A (restrictedSeries p l 0)) =
    Sum.elim p.y₀ fun l => algebraMap κ E (p.φ l 0) := by
  funext x
  rcases x with a | l
  · simpa [originalValues, restrictedInitialValue] using sum_algebraMap_repr_mul b (p.y₀ a)
  · simp only [originalValues, Sum.elim_inr, RingHom.id_apply, Function.comp_apply, restrictedSeries, matrixEntrySeries_zero]
    have : ∀ J, ∑ L, algebraMap A E (b.repr 1 J) * algebraMap A E (algebraMap κ A (if J = L then p.φ l 0 else 0)) * b L =
        algebraMap κ E (p.φ l 0) * (algebraMap A E (b.repr 1 J) * b J) := fun J => by
      rw [Finset.sum_eq_single J]
      · rw [if_pos rfl, ← IsScalarTower.algebraMap_apply]; ring
      · intro L _ hL; rw [if_neg (Ne.symm hL)]; simp
      · simp
    rw [Finset.sum_congr rfl fun J _ => this J, ← Finset.mul_sum, sum_algebraMap_repr_mul, mul_one]

theorem sum_restrictedSeries_linear_coeff (v : RestrictedUnknowns p n → A) (l : Fin p.r) (J L : Fin n) :
    ∑ q, algebraMap κ A (restrictedSeries p (l, J, L) (Finsupp.single q 1)) * v (restrictedArgument p (l, J, L) q) =
      ∑ i, algebraMap κ A (p.φ l (Finsupp.single i 1)) * v (Sum.inr ⟨l, entryEquivFin p n l (i, J, L)⟩) := by
  simp only [restrictedSeries, matrixEntrySeries_single, map_sum, Finset.sum_mul, restrictedArgument]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (entryEquivFin p n l (i, J, L))]
  · simp
  · intro q _ hq; rw [if_neg (Ne.symm hq)]; simp
  · simp

theorem differentialAt_add {B : Type u} [CommRing B] {σ : Type} [Fintype σ] (r : σ → B) (P : MvPolynomial σ B) (v w : σ → B) :
    differentialAt r P (v + w) = differentialAt r P v + differentialAt r P w := by
  simp [differentialAt, mul_add, Finset.sum_add_distrib]

theorem exists_differentialAt_restricted_sub_mem (R : Fin p.m → Fin n → MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) A)
    (hR : ∀ j, substGenericPoint b p (p.G j) = ∑ J, map (algebraMap A E) (R j J) * C (b J)) (t : RestrictedUnknowns p n → A) :
    ∃ v : RestrictedUnknowns p n → A, ∀ j, differentialAt (Sum.elim (restrictedInitialValue b p) fun l => algebraMap κ A (restrictedSeries p l 0))
      (Sum.elim (fun x => R x.1 x.2) (fun x => entryEquation b p x.1 x.2) j)
      (Sum.elim v fun l => ∑ i, algebraMap κ A (restrictedSeries p l (Finsupp.single i 1)) * v (restrictedArgument p l i)) - t j ∈ I := by
  classical
  let rE : Fin p.m ⊕ Fin p.r → E := Sum.elim p.y₀ fun l => algebraMap κ E (p.φ l 0)
  let s : Fin p.m ⊕ Fin p.r → E := Sum.elim 0 fun l => ∑ i, algebraMap κ E (p.φ l (Finsupp.single i 1)) *
    ∑ J, ∑ L, algebraMap A E (b.repr 1 J) * algebraMap A E (t (Sum.inr ⟨l, entryEquivFin p n l (i, J, L)⟩)) * b L
  obtain ⟨V, hV⟩ := exists_mulVec_sub_mem_of_isUnit_det_mod _ _ p.hJ
    fun j => ∑ J, algebraMap A E (t (Sum.inl (j, J))) * b J - differentialAt rE (p.G j) s
  let v1 : Fin p.m × Fin n → A := fun x => b.repr (V x.1) x.2
  let v : RestrictedUnknowns p n → A := Sum.elim v1 fun x => t (Sum.inr x) + entryLinearForm b p (RingHom.id A) v1 x.1 x.2
  refine ⟨v, ?_⟩
  rintro (⟨j, J⟩ | ⟨l, q⟩)
  swap
  · rw [Sum.elim_inr, differentialAt_entryEquation]
    simp [v]
  have hup : originalValues b p (RingHom.id E) (algebraMap A E ∘
      Sum.elim v fun l => ∑ i, algebraMap κ A (restrictedSeries p l (Finsupp.single i 1)) * v (restrictedArgument p l i)) =
      (Sum.elim V fun l => ∑ i, algebraMap κ E (p.φ l (Finsupp.single i 1)) * V (p.arg l i)) + s := by
    funext x
    rcases x with a | l
    · simpa [originalValues, v, v1, s] using sum_algebraMap_repr_mul b (V a)
    · simp only [originalValues, Sum.elim_inr, RingHom.id_apply, Function.comp_apply, sum_restrictedSeries_linear_coeff, Pi.add_apply, s]
      rw [← Finset.sum_add_distrib]
      have e1 : ∀ i, V (p.arg l i) = ∑ J, ∑ L, algebraMap A E (b.repr 1 J) *
          (∑ K, algebraMap A E (v1 (p.arg l i, K)) * algebraMap A E (structureConst b K J L)) * b L := fun i => by
        rw [sum_repr_one_mul_structureConst]; exact (sum_algebraMap_repr_mul b _).symm
      simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply, v, Sum.elim_inr, entryLinearForm, Equiv.symm_apply_apply,
        RingHom.id_apply, map_add]
      calc _ = ∑ i, ∑ J, ∑ L, algebraMap A E (b.repr 1 J) * (algebraMap κ E (p.φ l (Finsupp.single i 1)) *
            (algebraMap A E (t (Sum.inr ⟨l, entryEquivFin p n l (i, J, L)⟩)) +
              ∑ K, algebraMap A E (v1 (p.arg l i, K)) * algebraMap A E (structureConst b K J L))) * b L := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun (i : Fin (p.n l)) (J : Fin n) => ∑ L, _)]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [e1 i, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun L _ => by ring
  have h1 := (sum_coord_aeval_and_differentialAt b p (p.G j) (R j) (hR j) (Sum.elim (restrictedInitialValue b p) fun l => algebraMap κ A (restrictedSeries p l 0))
    (Sum.elim v fun l => ∑ i, algebraMap κ A (restrictedSeries p l (Finsupp.single i 1)) * v (restrictedArgument p l i))).2
  rw [originalValues_restrictedInitialValue, hup, differentialAt_add] at h1
  have h2 := hV j
  rw [jacobian_mulVec_eq_differentialAt] at h2
  have h3 := repr_mem_of_mem_map b I (e := ∑ J, algebraMap A E (differentialAt (Sum.elim (restrictedInitialValue b p) fun l =>
      algebraMap κ A (restrictedSeries p l 0)) (R j J) (Sum.elim v fun l => ∑ i, algebraMap κ A (restrictedSeries p l (Finsupp.single i 1)) *
        v (restrictedArgument p l i)) - t (Sum.inl (j, J))) * b J) (by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h1]
    convert h2 using 1
    ring) J
  rwa [repr_sum_algebraMap_mul] at h3

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_weilRestriction_solution [Module.Finite A E] (z : MvPolynomial (Fin p.m ⊕ Fin p.r) E) :
    ∃ gs : (A →+* F) → Fin n → F, (∀ Q : MvPolynomial (Fin n) A, IsHenselFunction κ I fun π => eval₂ π (gs π) Q) ∧
      ∀ π : A →+* F, IsAdmissible I π → ∀ χ : E →+* F, χ.comp (algebraMap A E) = π → ∀ t, p.IsSolutionAt χ t →
        eval₂ χ (Sum.elim t (p.seriesValue χ t)) z = ∑ J, gs π J * χ (b J) := by
  classical
  choose R hR using fun j => exists_eq_sum_map_mul_C b (substGenericPoint b p (p.G j))
  obtain ⟨Z, hZ⟩ := exists_eq_sum_map_mul_C b (substGenericPoint b p z)
  have hy0 : ∀ l q, entryLinearForm b p (RingHom.id A) (fun x => b.repr (p.y₀ x.1) x.2) l q ∈ I := fun l q =>
    Ideal.sum_mem _ fun K _ => I.mul_mem_right _ (repr_mem_of_mem_map b I (p.harg l _) K)
  obtain ⟨y, hy1, hy2⟩ := exists_isHenselFunction_solution (F := F) I (restrictedArity p) (restrictedArgument p) (restrictedSeries p)
    (Sum.elim (fun x => R x.1 x.2) fun x => entryEquation b p x.1 x.2) (restrictedInitialValue b p) (fun l q => hy0 _ _) (by
      rintro (⟨j, J⟩ | ⟨l, q⟩)
      · have h1 := (sum_coord_aeval_and_differentialAt b p (p.G j) (R j) (hR j) (Sum.elim (restrictedInitialValue b p) fun l => algebraMap κ A (restrictedSeries p l 0)) 0).1
        rw [originalValues_restrictedInitialValue] at h1
        have h2 := repr_mem_of_mem_map b I (h1 ▸ p.hG j) J
        rwa [repr_sum_algebraMap_mul] at h2
      · rw [Sum.elim_inr, aeval_def, eval₂_entryEquation]
        simp [restrictedInitialValue, entryLinearForm]) (exists_differentialAt_restricted_sub_mem b p R hR)
  refine ⟨fun π J => eval₂ π (valuesWithPlaceholders (restrictedArity p) (restrictedArgument p) (restrictedSeries p) π (y π)) (Z J), fun Q => ?_, fun π hπ χ hχ t ht => ?_⟩
  · convert hy1 (bind₁ Z Q) using 2 with π
    rw [← coe_eval₂Hom π (valuesWithPlaceholders _ _ _ π (y π)), eval₂Hom_bind₁]
    rfl
  obtain ⟨s1, s2⟩ := hy2 π hπ
  have hA := FiniteAlgebraCompletion.isAdmissible_map_of_finite I π hπ χ hχ
  have hχπ : ∀ a, χ (algebraMap A E a) = π a := fun a => by rw [← hχ]; rfl
  set u := valuesWithPlaceholders (restrictedArity p) (restrictedArgument p) (restrictedSeries p) π (y π) with hu
  let t' : Fin p.m → F := fun a => ∑ K, y π (Sum.inl (a, K)) * χ (b K)
  have hW : ∀ l q, y π (Sum.inr ⟨l, q⟩) = entryLinearForm b p π (fun x => y π (Sum.inl x)) l q := fun l q => by
    have := s1 (Sum.inr ⟨l, q⟩)
    rw [Sum.elim_inr, eval₂_entryEquation] at this
    exact sub_eq_zero.1 this
  have hup : originalValues b p χ u = Sum.elim t' (p.seriesValue χ t') := by
    funext x
    rcases x with a | l
    · rfl
    · have h := sum_matrixEntrySeries_eq_tsum_of_eigenvector (entryEquivFin p n l) (π.comp (algebraMap κ A)) (fun c => hπ.1 _) (p.φ l)
        (fun q => y π (Sum.inr ⟨l, q⟩)) (fun q => by
          have h1 := s2 (Sum.inr ⟨l, q⟩)
          have h2 : ‖π (restrictedInitialValue b p (Sum.inr ⟨l, q⟩))‖ < 1 := hπ.2 _ (hy0 l q)
          rw [← sub_add_cancel (y π (Sum.inr ⟨l, q⟩)) (π (restrictedInitialValue b p (Sum.inr ⟨l, q⟩)))]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2))
        (fun J => χ (b J)) (fun i => t' (p.arg l i)) (fun i J => by
          simp only [hW, entryLinearForm, Equiv.symm_apply_apply, t', Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [mul_assoc, ← map_mul, ← sum_algebraMap_structureConst_mul, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun L _ => by rw [map_mul, hχπ, mul_assoc])
        (fun J => χ (algebraMap A E (b.repr 1 J))) (by
          simp only [← map_mul, ← map_sum]; rw [sum_algebraMap_repr_mul, map_one])
      refine h.trans ?_
      simp only [Sum.elim_inr, ImplicitPresentation.seriesValue, RingHom.comp_apply, IsScalarTower.algebraMap_apply κ A E, hχπ]
  have hev : ∀ (P : MvPolynomial (Fin p.m ⊕ Fin p.r) E) (S : Fin n → MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) A),
      substGenericPoint b p P = ∑ J, map (algebraMap A E) (S J) * C (b J) →
      eval₂ χ (Sum.elim t' (p.seriesValue χ t')) P = ∑ J, eval₂ π u (S J) * χ (b J) := fun P S h => by
    rw [← hup, ← eval₂_substGenericPoint, eval₂_eq_sum_eval₂_coord b χ u _ S h, hχ]
  have ht' : p.IsSolutionAt χ t' := by
    refine ⟨fun j => ?_, fun a => ?_⟩
    · rw [hev _ _ (hR j)]
      refine Finset.sum_eq_zero fun J _ => ?_
      have := s1 (Sum.inl (j, J))
      rw [Sum.elim_inl] at this
      rw [this, zero_mul]
    · have e1 : χ (p.y₀ a) = ∑ K, π (restrictedInitialValue b p (Sum.inl (a, K))) * χ (b K) := by
        conv_lhs => rw [← sum_algebraMap_repr_mul b (p.y₀ a), map_sum]
        simp only [map_mul, hχπ, restrictedInitialValue, Sum.elim_inl]
      rw [e1, ← Finset.sum_sub_distrib]
      obtain ⟨θ, hθ1, hθ⟩ : ∃ θ : ℝ, θ < 1 ∧ ∀ K, ‖y π (Sum.inl (a, K)) - π (restrictedInitialValue b p (Sum.inl (a, K)))‖ ≤ θ :=
        ⟨_, (pi_norm_lt_iff one_pos).2 fun K => s2 (Sum.inl (a, K)), fun K =>
          norm_le_pi_norm (fun K => y π (Sum.inl (a, K)) - π (restrictedInitialValue b p (Sum.inl (a, K)))) K⟩
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := max θ 0) (le_max_right _ _)
        fun K _ => ?_) (max_lt hθ1 one_pos)
      rw [← sub_mul, norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (hA.1 _)).trans (hθ K)).trans (le_max_left _ _)
  rw [(existsUniqueSolution_forall κ E F _ p χ hA).unique ht ht', hev _ _ hZ]

end Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
