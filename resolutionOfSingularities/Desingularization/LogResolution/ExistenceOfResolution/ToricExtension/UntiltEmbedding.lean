import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltEmbeddingProperty
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltEmbedding
section
open NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfValuation.exists_pow_mul_le_one {L : Type u} [Field L] (v : Valuation L ℝ≥0) (q : L) (hq : v q < 1) (x : L) :
    ∃ m : ℕ, v (q ^ m * x) ≤ 1 := by
  by_cases hx : v x = 0
  · exact ⟨0, by simp [hx]⟩
  · have h0 : 0 < (v x)⁻¹ := inv_pos.2 (pos_iff_ne_zero.2 hx)
    obtain ⟨m, hm⟩ := _root_.exists_pow_lt_of_lt_one h0 hq
    refine ⟨m, ?_⟩
    rw [map_mul, map_pow]
    calc v q ^ m * v x ≤ (v x)⁻¹ * v x := by gcongr
      _ = 1 := inv_mul_cancel₀ hx

end

section
open NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.exists_untilt_embedding_of_valuation : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsUntiltEmbeddingOfValuation := by
  intro p _ O _ _ _ V L _ _ hgen v hvp hAC hF1 hPS hC
  classical
  obtain ⟨s, hs⟩ := hgen
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  choose m hm using fun x : L => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfValuation.exists_pow_mul_le_one v (p : L) hvp x
  let T : Finset L := s.image (fun x => (p : L) ^ m x * x)
  let A₀ : Subalgebra ℤ L := Algebra.adjoin ℤ (T : Set L)
  have : Algebra.FiniteType ℤ A₀ :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset T)
  have memA : ∀ a : L, a ∈ A₀ ↔ a ∈ Subring.closure (T : Set L) := fun a => by
    show a ∈ Algebra.adjoin ℤ (T : Set L) ↔ _
    rw [Algebra.adjoin_int]; rfl
  have hle1 : ∀ a : A₀, v (a : L) ≤ 1 := by
    intro a
    have hc : Subring.closure (T : Set L) ≤ v.integer := Subring.closure_le.2 (by
      intro y hy
      simp only [T, Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨x, -, rfl⟩ := hy
      exact hm x)
    exact hc ((memA a).1 a.2)
  have htop : ∀ z : L, z ∈ Subfield.closure (T : Set L) := by
    intro z
    let F' : IntermediateField ℚ L :=
      (Subfield.closure (T : Set L)).toIntermediateField (fun q => by
        rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q)
    have hle : IntermediateField.adjoin ℚ (s : Set L) ≤ F' := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      show x ∈ Subfield.closure (T : Set L)
      have h1 : (p : L) ^ m x * x ∈ Subfield.closure (T : Set L) :=
        Subfield.subset_closure (by
          simp only [T, Finset.mem_coe, Finset.mem_image]; exact ⟨x, hx, rfl⟩)
      have h2 : (p : L) ^ m x ∈ Subfield.closure (T : Set L) :=
        pow_mem (natCast_mem (Subfield.closure (T : Set L)) p) _
      have h3 := div_mem h1 h2
      rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)] at h3
    have hz : z ∈ IntermediateField.adjoin ℚ (s : Set L) := by rw [hs]; trivial
    exact hle hz
  have hfr : ∀ z : L, ∃ a : A₀, ∃ b : A₀, (b : L) ≠ 0 ∧ z * b = a := by
    intro z
    obtain ⟨y, hy, w, hw, e⟩ := Subfield.mem_closure_iff.1 (htop z)
    by_cases hw0 : w = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [← e, hw0]; simp
    · refine ⟨⟨y, (memA y).2 hy⟩, ⟨w, (memA w).2 hw⟩, hw0, ?_⟩
      show z * w = y
      rw [← e]; field_simp
  let w₀ : A₀ → ℝ≥0 := fun a => v (a : L)
  have hsemi : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w₀ := by
    refine ⟨by simp [w₀], by simp [w₀], fun x y => by simp [w₀], fun x y => ?_⟩
    show v ((x : L) + y) ≤ max (v x) (v y)
    exact v.map_add _ _
  have hpl : w₀ (p : A₀) < 1 := by
    show v ((p : A₀) : L) < 1
    simpa using hvp
  obtain ⟨ξ, η₀, hξ, hn⟩ := hPS hAC hF1 A₀ w₀ hsemi hle1 hpl
  obtain ⟨-, hD, hmul, -, h0, hιn, -⟩ := hC ξ hξ
  have := hD
  let S : Submonoid A₀ :=
    { carrier := {a | (a : L) ≠ 0}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        show ((a * b : A₀) : L) ≠ 0
        push_cast; exact mul_ne_zero ha hb }
  have hL : IsLocalization S L := by
    rw [isLocalization_iff]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · exact (IsUnit.mk0 _ hy)
    · obtain ⟨a, b, hb, e⟩ := hfr z
      exact ⟨(a, ⟨b, hb⟩), e⟩
    · have hxy' : (x : L) = y := hxy
      simp [Subtype.ext hxy']
  let g : A₀ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ := (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)).comp η₀
  have nO0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ 0 = 0 := by
    have h := hιn 0
    rw [map_zero, (h0 0).2 rfl] at h
    exact h.symm
  have hgn : ∀ a : A₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (g a) = v (a : L) := fun a => by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (algebraMap _ _ (η₀ a)) = _
    rw [hιn, hn]
  have hg : ∀ y : S, IsUnit (g y) := by
    rintro ⟨y, hy⟩
    have hne : η₀ y ≠ 0 := by
      intro e
      have h := hn y
      rw [e, nO0] at h
      exact hy ((Valuation.zero_iff v).1 h.symm)
    exact IsLocalization.map_units (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)
      (⟨η₀ y, mem_nonZeroDivisors_of_ne_zero hne⟩ : nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ))
  let η : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ := IsLocalization.lift (M := S) hg
  refine ⟨ξ, η, hξ, fun z => ?_⟩
  obtain ⟨⟨a, ⟨b, hb⟩⟩, e⟩ := IsLocalization.surj S z
  have e1 : η z * g b = g a := by
    have h := congrArg η e
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h
    exact h
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (η z) * v (b : L) = v (a : L) := by
    rw [← hgn, ← hgn, ← hmul, e1]
  have e3 : v z * v (b : L) = v (a : L) := by
    rw [← map_mul]; exact congrArg v e
  have hb0 : v (b : L) ≠ 0 := fun h => hb ((Valuation.zero_iff v).1 h)
  exact mul_right_cancel₀ hb0 (e2.trans e3.symm)

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltEmbedding
