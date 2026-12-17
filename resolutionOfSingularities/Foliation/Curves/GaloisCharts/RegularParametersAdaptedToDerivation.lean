import Mathlib
import Foliation.Curves.GaloisCharts.WeightedMonomialIdeal
import Foliation.Curves.GaloisCharts.NilpotentAdaptedSpanningFamily

namespace Foliation.Curves.GaloisCharts

open IsLocalRing Submodule

universe u

section Cot

variable {O : Type*} [CommRing O] [IsLocalRing O] {θ : O → O}

theorem leibniz_mem_maximalIdeal_sq_of_mem_maximalIdeal_sq (hadd : ∀ a b, θ (a + b) = θ a + θ b) (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hθ : ∀ a, θ a ∈ maximalIdeal O) : ∀ z ∈ maximalIdeal O ^ 2, θ z ∈ maximalIdeal O ^ 2 := by
  intro z hz
  rw [pow_two] at hz ⊢
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    rw [hmul]
    exact AddMemClass.add_mem (Ideal.mul_mem_mul ha (hθ b)) (Ideal.mul_mem_mul hb (hθ a))
  · intro y z hy hz
    rw [hadd]; exact AddMemClass.add_mem hy hz

noncomputable def leibnizToCotangent (hadd : ∀ a b, θ (a + b) = θ a + θ b) (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hθ : ∀ a, θ a ∈ maximalIdeal O) : maximalIdeal O →ₗ[O] CotangentSpace O where
  toFun z := (maximalIdeal O).toCotangent ⟨θ z, hθ z⟩
  map_add' a b := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    simp [hadd]
  map_smul' c z := by
    rw [RingHom.id_apply, ← _root_.map_smul, Ideal.toCotangent_eq]
    simp only [Submodule.coe_smul, smul_eq_mul, hmul, add_sub_cancel_left]
    rw [pow_two]
    exact Ideal.mul_mem_mul z.2 (hθ c)

noncomputable def leibnizCotangentEndOverRing (hadd : ∀ a b, θ (a + b) = θ a + θ b) (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hθ : ∀ a, θ a ∈ maximalIdeal O) : CotangentSpace O →ₗ[O] CotangentSpace O :=
  Submodule.liftQ ((maximalIdeal O) • ⊤ : Submodule O (maximalIdeal O)) (leibnizToCotangent hadd hmul hθ) (by
    intro z hz
    have hz2 : (z : O) ∈ maximalIdeal O ^ 2 :=
      (maximalIdeal O).mem_toCotangent_ker.mp (by
        show z ∈ LinearMap.ker (Submodule.mkQ _)
        rw [Submodule.ker_mkQ]; exact hz)
    rw [LinearMap.mem_ker]
    show (maximalIdeal O).toCotangent ⟨θ z, hθ z⟩ = 0
    rw [Ideal.toCotangent_eq_zero]
    exact leibniz_mem_maximalIdeal_sq_of_mem_maximalIdeal_sq hadd hmul hθ _ hz2)

noncomputable def leibnizCotangentEnd (hadd : ∀ a b, θ (a + b) = θ a + θ b) (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hθ : ∀ a, θ a ∈ maximalIdeal O) : CotangentSpace O →ₗ[ResidueField O] CotangentSpace O :=
  (leibnizCotangentEndOverRing hadd hmul hθ).extendScalarsOfSurjective residue_surjective

theorem leibnizCotangentEnd_toCotangent (hadd : ∀ a b, θ (a + b) = θ a + θ b) (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hθ : ∀ a, θ a ∈ maximalIdeal O) (z : maximalIdeal O) :
    leibnizCotangentEnd hadd hmul hθ ((maximalIdeal O).toCotangent z) = (maximalIdeal O).toCotangent ⟨θ z, hθ z⟩ :=
  rfl

theorem iterate_mem_maximalIdeal_of_map_mem_maximalIdeal (hθ : ∀ a, θ a ∈ maximalIdeal O) (j : ℕ) (z : O) (hz : z ∈ maximalIdeal O) :
    θ^[j] z ∈ maximalIdeal O := by
  induction j generalizing z with
  | zero => simpa using hz
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih _ (hθ z)

theorem leibnizCotangentEnd_pow_toCotangent (hadd : ∀ a b, θ (a + b) = θ a + θ b) (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hθ : ∀ a, θ a ∈ maximalIdeal O) (j : ℕ) (z : maximalIdeal O) :
    (leibnizCotangentEnd hadd hmul hθ ^ j) ((maximalIdeal O).toCotangent z) =
      (maximalIdeal O).toCotangent ⟨θ^[j] z, iterate_mem_maximalIdeal_of_map_mem_maximalIdeal hθ j z z.2⟩ := by
  induction j generalizing z with
  | zero => rw [_root_.pow_zero, Module.End.one_apply]; rfl
  | succ j ih => rw [_root_.pow_succ, Module.End.mul_apply, leibnizCotangentEnd_toCotangent, ih]; rfl

theorem mem_span_sup_maximalIdeal_sq_of_toCotangent_mem_span {ι : Type*} (z : ι → maximalIdeal O) (T : Set ι) (y : maximalIdeal O)
    (hy : (maximalIdeal O).toCotangent y ∈
      Submodule.span (ResidueField O) ((fun k => (maximalIdeal O).toCotangent (z k)) '' T)) :
    (y : O) ∈ Ideal.span ((fun k => (z k : O)) '' T) ⊔ maximalIdeal O ^ 2 := by
  let P : Ideal O := Ideal.span ((fun k => (z k : O)) '' T) ⊔ maximalIdeal O ^ 2
  let Q : Submodule O (maximalIdeal O) := Submodule.comap (maximalIdeal O).subtype P
  have hQ : Submodule.span O ((fun k => (maximalIdeal O).toCotangent (z k)) '' T) ≤
      Q.map (maximalIdeal O).toCotangent := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨z k, Ideal.mem_sup_left (Ideal.subset_span ⟨k, hk, rfl⟩), rfl⟩
  have hy2 : (maximalIdeal O).toCotangent y ∈
      Submodule.span O ((fun k => (maximalIdeal O).toCotangent (z k)) '' T) := by
    rw [← Submodule.restrictScalars_span O (ResidueField O) residue_surjective]
    exact hy
  obtain ⟨y', hy'Q, hyy'⟩ := hQ hy2
  have hd : ((y : O) - y') ∈ maximalIdeal O ^ 2 := (maximalIdeal O).toCotangent_eq.mp hyy'.symm
  have : (y : O) = y' + ((y : O) - y') := by ring
  rw [this]
  exact AddMemClass.add_mem (Submodule.mem_comap.mp hy'Q) (Ideal.mem_sup_right hd)

end Cot

theorem existsParamsAdaptedToNilpotentLeibnizMap : ExistsParamsAdaptedToNilpotentLeibnizMap.{u} := by
  intro O _ _ n hdim hn θ hadd hmul hθ hr
  obtain ⟨r, hr⟩ := hr
  have hfr : Module.finrank (ResidueField O) (CotangentSpace O) = n := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := O)).mp inferInstance
    rw [hdim] at h
    exact_mod_cast h
  let N := leibnizCotangentEnd hadd hmul hθ
  have hrN : ∀ u, (N ^ r) u = 0 := by
    intro u
    obtain ⟨z, rfl⟩ := (maximalIdeal O).toCotangent_surjective u
    rw [leibnizCotangentEnd_pow_toCotangent, Ideal.toCotangent_eq_zero]
    exact hr z z.2
  obtain ⟨v, lv, L, hspan, hlv, ⟨i1, hi1⟩, ⟨jL, hjL⟩, hNv⟩ := exists_spanning_family_adapted_to_nilpotent N r hrN n hfr hn
  choose z hz using fun i => (maximalIdeal O).toCotangent_surjective (v i)
  let x : Fin n → O := fun i => (z i : O)
  let w : Fin n → ℕ := fun i => 2 * L - lv i
  have hspanx : Ideal.span (Set.range x) = maximalIdeal O := by
    have h1 : Submodule.span O (Set.range z) = ⊤ := by
      rw [← CotangentSpace.span_image_eq_top_iff, ← Set.range_comp]
      rw [show (maximalIdeal O).toCotangent ∘ z = v from funext hz, hspan]
    have h2 := congrArg (Submodule.map (maximalIdeal O).subtype) h1
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h2
    exact h2
  have hmL : maximalIdeal O ≤ weightedIdeal x w L := by
    rw [← hspanx, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have := hlv k
    exact weightedIdeal_antitone x w (show L ≤ w k by simp only [w]; omega) (param_mem_weightedIdeal_weight x w k)
  have hm2 : maximalIdeal O ^ 2 ≤ weightedIdeal x w (2 * L) := by
    calc maximalIdeal O ^ 2 = maximalIdeal O * maximalIdeal O := pow_two _
      _ ≤ weightedIdeal x w L * weightedIdeal x w L := Ideal.mul_mono hmL hmL
      _ ≤ weightedIdeal x w (L + L) := weightedIdeal_mul_le x w L L
      _ ≤ weightedIdeal x w (2 * L) := weightedIdeal_antitone x w (by omega)
  refine ⟨x, w, hspanx, ?_, ?_, i1, jL, ?_⟩
  · intro i; have := hlv i; simp only [w]; omega
  · intro i
    have hmem := mem_span_sup_maximalIdeal_sq_of_toCotangent_mem_span z {k | lv k < lv i} ⟨θ (x i), hθ (x i)⟩ (by
      rw [← leibnizCotangentEnd_toCotangent hadd hmul hθ (z i)]
      show N ((maximalIdeal O).toCotangent (z i)) ∈ _
      rw [hz i]
      rw [show (fun k => (maximalIdeal O).toCotangent (z k)) = v from funext hz]
      exact hNv i)
    refine (sup_le ?_ (hm2.trans (weightedIdeal_antitone x w ?_))) hmem
    · rw [Ideal.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have := hlv k; have := hlv i
      exact weightedIdeal_antitone x w (show w i + 1 ≤ w k by simp only [w]; simp only [Set.mem_ofPred_eq] at hk; omega)
        (param_mem_weightedIdeal_weight x w k)
    · have := hlv i; simp only [w]; omega
  · have := hlv i1; have := hlv jL; simp only [w]; omega

end Foliation.Curves.GaloisCharts
