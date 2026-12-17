import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.NonvanishingMinors
section

open Matrix Module

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.exists_minor_ne_zero_of_linearIndependent {K : Type*} [Field K] {m n : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (hM : LinearIndependent K M.row) : ∃ f : Fin m → Fin n, StrictMono f ∧ (M.submatrix id f).det ≠ 0 := by
  classical
  have hspan : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_col, hM.rank_matrix]
    simp
  obtain ⟨b, -, -, hsub, hli⟩ := exists_linearIndepOn_extension (K := K) (v := M.col) (s := ∅)
    (t := Set.univ) (linearIndepOn_empty K M.col) (Set.empty_subset _)
  have hli' : LinearIndependent K (fun x : b => M.col x) := hli
  have hspanb : ⊤ ≤ Submodule.span K (Set.range (fun x : b => M.col x)) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h1 := hsub ⟨i, Set.mem_univ _, rfl⟩
    have h2 : M.col '' b = Set.range (fun x : b => M.col x) := Set.image_eq_range _ _
    rw [h2] at h1
    exact h1
  let B := Basis.mk hli' hspanb
  have hcard : b.toFinset.card = m := by
    have h1 := Module.finrank_eq_card_basis B
    simp only [Module.finrank_fin_fun] at h1
    rw [h1, Set.toFinset_card]
  let f := b.toFinset.orderEmbOfFin hcard
  have hmem : ∀ k, f k ∈ b := fun k =>
    Set.mem_toFinset.mp (b.toFinset.orderEmbOfFin_mem hcard k)
  let e : Fin m → b := fun k => ⟨f k, hmem k⟩
  have he : Function.Injective e := by
    intro x y hxy
    have hv := congrArg (Subtype.val : b → Fin n) hxy
    exact f.injective hv
  have hcols : LinearIndependent K (M.submatrix id f).col := by
    have : (M.submatrix id f).col = (fun x : b => M.col x) ∘ e := by
      funext k a
      rfl
    rw [this]
    exact hli'.comp e he
  refine ⟨f, f.strictMono, ?_⟩
  have hu := (Matrix.linearIndependent_cols_iff_isUnit).mp hcols
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.exists_minor_not_mem_of_independent {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) A) (hind : ∀ μ : Fin m → A, (∀ i, ∑ a, μ a * M a i ∈ P) → ∀ a, μ a ∈ P) :
    ∃ f : Fin m → Fin n, StrictMono f ∧ (M.submatrix id f).det ∉ P := by
  classical
  let φ : A →+* FractionRing (A ⧸ P) :=
    (algebraMap (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mk P)
  have hφ : ∀ x, φ x = 0 ↔ x ∈ P := fun x => by
    simp only [φ, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P))),
      Ideal.Quotient.eq_zero_iff_mem]
  have hR : LinearIndependent (A ⧸ P) (M.map φ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    choose μ hμ using fun a => Ideal.Quotient.mk_surjective (I := P) (g a)
    have hrow : ∀ i, ∑ b, μ b * M b i ∈ P := by
      intro i
      rw [← hφ]
      have := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, Matrix.map_apply, Pi.zero_apply] at this
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, Algebra.smul_def, ← hμ b]
      rfl
    rw [← hμ a, Ideal.Quotient.eq_zero_iff_mem]
    exact hind μ hrow a
  have hK := (LinearIndependent.iff_fractionRing (A ⧸ P) (FractionRing (A ⧸ P))).mp hR
  obtain ⟨f, hf, hdet⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.exists_minor_ne_zero_of_linearIndependent (M.map φ) hK
  refine ⟨f, hf, fun hmem => hdet ?_⟩
  have h1 : (M.map φ).submatrix id f = φ.mapMatrix (M.submatrix id f) := rfl
  rw [h1, ← RingHom.map_det, (hφ _).mpr hmem]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.NonvanishingMinors
