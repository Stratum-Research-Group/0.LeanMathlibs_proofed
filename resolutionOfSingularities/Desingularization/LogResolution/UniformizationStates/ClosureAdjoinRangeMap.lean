import Desingularization.LogResolution.UniformizationStates.PullbackPolynomial
open Polynomial IntermediateField

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] (ι : M →+* Ω) {K' : Subfield M} {e : ℕ} {s : Fin e → M}

theorem map_mem_adjoinRange {x : M} (hx : x ∈ K' ⊔ Subfield.closure (Set.range s)) :
    ι x ∈ adjoinRange (K'.map ι) (fun i => ι (s i)) := by
  have h : K' ⊔ Subfield.closure (Set.range s) ≤ (adjoinRange (K'.map ι) (fun i => ι (s i))).comap ι := by
    refine sup_le (fun y hy => le_sup_left (a := K'.map ι) (Subfield.mem_map.2 ⟨y, hy, rfl⟩)) ?_
    rw [Subfield.closure_le]
    rintro _ ⟨i, rfl⟩
    exact le_sup_right (a := K'.map ι) (Subfield.subset_closure ⟨i, rfl⟩)
  exact h hx

theorem exists_map_eq_of_mem_adjoinRange {y : Ω} (hy : y ∈ adjoinRange (K'.map ι) (fun i => ι (s i))) :
    ∃ x ∈ K' ⊔ Subfield.closure (Set.range s), ι x = y := by
  have h : adjoinRange (K'.map ι) (fun i => ι (s i)) ≤ (K' ⊔ Subfield.closure (Set.range s)).map ι := by
    refine sup_le (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      exact Subfield.mem_map.2 ⟨y, le_sup_left (a := K') hy, rfl⟩) ?_
    rw [Subfield.closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subfield.mem_map.2 ⟨s i, le_sup_right (a := K') (Subfield.subset_closure ⟨i, rfl⟩), rfl⟩
  exact Subfield.mem_map.1 (h hy)

theorem isSeparable_map {θ : M} (hsep : IsSeparable (K' ⊔ Subfield.closure (Set.range s) : Subfield M) θ) :
    IsSeparable (closureAdjoinRange (K'.map ι) (fun i => ι (s i))) (ι θ) := by
  set E := (K' ⊔ Subfield.closure (Set.range s) : Subfield M)
  set Kc := closureAdjoinRange (K'.map ι) (fun i => ι (s i))
  let ψ : E →+* Kc :=
    { toFun := fun x => ⟨ι x, adjoinRange_le_closureAdjoinRange (map_mem_adjoinRange ι x.2)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hq : ((minpoly E θ).map ψ).Separable :=
    Polynomial.Separable.map (show (minpoly E θ).Separable from hsep)
  have hev : aeval (ι θ) ((minpoly E θ).map ψ) = 0 := by
    have h0 := minpoly.aeval E θ
    have h1 : aeval (ι θ) ((minpoly E θ).map ψ) = ι (aeval θ (minpoly E θ)) := by
      rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
      rfl
    rw [h1, h0, map_zero]
  exact hq.of_dvd (minpoly.dvd Kc (ι θ) hev)

theorem sup_closure_range_le_sup_closure_insert {θ : M} {F : Subfield M} (hF : F = K' ⊔ Subfield.closure (insert θ (Set.range s))) :
    K' ⊔ Subfield.closure (Set.range s) ≤ F := by
  rw [hF]; exact sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) _

theorem mem_sup_closure_insert {θ : M} {F : Subfield M} (hF : F = K' ⊔ Subfield.closure (insert θ (Set.range s))) :
    θ ∈ F := by
  rw [hF]; exact le_sup_right (a := K') (Subfield.subset_closure (Set.mem_insert _ _))

theorem map_mem_adjoin_closureAdjoinRange {θ : M} {F : Subfield M} (hF : F = K' ⊔ Subfield.closure (insert θ (Set.range s)))
    {x : M} (hx : x ∈ F) : ι x ∈ (closureAdjoinRange (K'.map ι) (fun i => ι (s i)))⟮ι θ⟯ := by
  set Kc := closureAdjoinRange (K'.map ι) (fun i => ι (s i))
  have h : F ≤ ((Kc⟮ι θ⟯).toSubfield).comap ι := by
    rw [hF]
    refine sup_le (fun y hy => ?_) ?_
    · exact IntermediateField.algebraMap_mem (Kc⟮ι θ⟯)
        (⟨ι y, le_closureAdjoinRange (Subfield.mem_map.2 ⟨y, hy, rfl⟩)⟩ : Kc)
    · rw [Subfield.closure_le]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact mem_adjoin_simple_self Kc (ι _)
      · exact IntermediateField.algebraMap_mem (Kc⟮ι θ⟯) (⟨ι (s i), apply_mem_closureAdjoinRange i⟩ : Kc)
  exact h hx

theorem exists_norm_sub_map_lt (hι : ∀ x, ‖ι x‖ = ‖x‖) {θ : M} {F : Subfield M}
    (hF : F = K' ⊔ Subfield.closure (insert θ (Set.range s)))
    (hint : IsIntegral (closureAdjoinRange (K'.map ι) (fun i => ι (s i))) (ι θ)) {z : Ω}
    (hz : z ∈ (closureAdjoinRange (K'.map ι) (fun i => ι (s i)))⟮ι θ⟯) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ F, ‖z - ι x‖ < ε := by
  classical
  set Kc := closureAdjoinRange (K'.map ι) (fun i => ι (s i))
  have hz' : z ∈ (Kc⟮ι θ⟯).toSubalgebra := hz
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨P, rfl⟩ := hz'
  set N := P.natDegree
  set B := (max 1 ‖ι θ‖) ^ N
  have hB : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  set δ := ε / (2 * B)
  have hδ : 0 < δ := by positivity
  have happ : ∀ k : ℕ, ∃ x ∈ K' ⊔ Subfield.closure (Set.range s),
      ‖((P.coeff k : Kc) : Ω) - ι x‖ < δ := by
    intro k
    obtain ⟨y, hy, hyd⟩ := exists_mem_adjoinRange_norm_sub_lt (P.coeff k).2 hδ
    obtain ⟨x, hx, rfl⟩ := exists_map_eq_of_mem_adjoinRange ι hy
    exact ⟨x, hx, hyd⟩
  choose ex hex hexd using happ
  refine ⟨∑ k ∈ Finset.range (N + 1), ex k * θ ^ k, sum_mem fun k _ =>
    mul_mem (sup_closure_range_le_sup_closure_insert hF (hex k)) (pow_mem (mem_sup_closure_insert hF) _), ?_⟩
  have hz2 : (aeval (ι θ)).toRingHom P =
      ∑ k ∈ Finset.range (N + 1), ((P.coeff k : Kc) : Ω) * (ι θ) ^ k := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]; rfl
  rw [hz2, map_sum, ← Finset.sum_sub_distrib]
  have hbound : ∀ k ∈ Finset.range (N + 1),
      ‖((P.coeff k : Kc) : Ω) * (ι θ) ^ k - ι (ex k * θ ^ k)‖ ≤ δ * B := by
    intro k hk
    rw [map_mul, map_pow, ← sub_mul, norm_mul, norm_pow]
    refine mul_le_mul (hexd k).le ?_ (by positivity) hδ.le
    calc ‖ι θ‖ ^ k ≤ (max 1 ‖ι θ‖) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ B := pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  refine lt_of_le_of_lt
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hbound) ?_
  have hδB : δ * B = ε / 2 := by simp only [δ]; field_simp
  rw [hδB]; linarith

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields
