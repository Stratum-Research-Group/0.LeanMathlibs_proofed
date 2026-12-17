import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionCocycle
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {κ : Type u} [Field κ] {M : ℕ} {I : Ideal (MvPolynomial (Fin M) κ)}
  {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (hR : CoordinateRepresentation.{u}) (F : CoordinateFrame I Cb) (hIC : ∀ G ∈ I, G ∈ Cb)

def seriesGenerator : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ) := fun a b => X (a, b)

def automorphism : Matrix (Fin F.m) (Fin F.m) (MvPolynomial (Fin M × Fin M) κ) :=
  Matrix.of fun i i' => pairing C (linearSection hR F hIC i') (substitution seriesGenerator (map C (F.y i)))

lemma section_eq (g : Matrix (Fin M) (Fin M) κ) :
    (automorphism hR F hIC).map (eval fun z => g z.1 z.2) = substitutionHom hR F hIC g := by
  refine Matrix.ext fun i i' => ?_
  simp only [Matrix.map_apply, automorphism, substitutionHom, Matrix.of_apply]
  set ψ : MvPolynomial (Fin M × Fin M) κ →+* κ := eval fun z => g z.1 z.2
  have hψC : ψ.comp C = RingHom.id κ := by ext c; simp [ψ]
  have hXg : (seriesGenerator : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ)).map ψ = g := by
    ext a b; simp [ψ, seriesGenerator]
  rw [map_pair, hψC, map_substitution, hXg, map_map, hψC, MvPolynomial.map_id]

lemma stabilizer_cocycle {g : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g) (hu : IsUpperTriangular g) :
    Stabilizer (RingHom.id κ) F.ideal (substitutionHom hR F hIC g) := by
  obtain ⟨hTri, hdiag, -, hst⟩ := cocycle_spec hR F hIC hg
  refine ⟨⟨fun i => ?_, hTri⟩, hst⟩
  rw [hdiag i]
  exact Finset.prod_eq_one fun a _ => by rw [hu.1 a, one_pow]

lemma cocycle_eq_one_of_fixes {g : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g)
    (h : ∀ G ∈ Cb, substitution g G - G ∈ I) : substitutionHom hR F hIC g = 1 :=
  (cocycle_eq_one_iff hR F hIC hg).2 fun i => h _ (F.mem i)

lemma fixes_of_cocycle_eq_one {g : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g)
    (h : substitutionHom hR F hIC g = 1) : ∀ G ∈ Cb, substitution g G - G ∈ I :=
  fixes_closure F hg ((cocycle_eq_one_iff hR F hIC hg).1 h)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (A : GroupActionData U) (n : ℕ)
  (hι : ∀ r : residue U.K', ∃ y : residueSeriesRing U, (y : P) ∈ extensionCoefficient U (A.E n) ∧ reduction U y = residueFieldInclusion U r)

lemma ideal_le_closure : ∀ G ∈ U.I, G ∈ extensionCoefficientBound U (A.E n) hι := by
  intro G hG
  refine ⟨0, (extensionCoefficient U (A.E n)).zero_mem, ?_⟩
  rw [map_zero, eq_comm, ← mem_ideal_iff]; exact hG

lemma normal_invariantField {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (y : U.AA) (hy : (y : P) ∈ extensionCoefficient U (A.E n)) :
    ((θ y : U.AA) : P) ∈ extensionCoefficient U (A.E n) := by
  rw [mem_completion] at hy ⊢
  intro ε hε
  have h1 : θ⁻¹ * ε * θ⁻¹⁻¹ ∈ A.E n := A.normal n θ⁻¹ (A.Γ.inv_mem hθ) ε hε
  rw [inv_inv] at h1
  have h2 := hy _ h1
  calc ε (θ y) = (θ * θ⁻¹) (ε (θ y)) := by rw [mul_inv_cancel]; rfl
    _ = θ ((θ⁻¹ * ε * θ) y) := rfl
    _ = θ y := by rw [h2]

lemma isGood_hom {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) :
    IsAdmissibleSeries (I := U.I) (Cb := extensionCoefficientBound U (A.E n) hι) (representation U A θ) ∧ IsUpperTriangular (representation U A θ) := by
  obtain ⟨hu, hact⟩ := hom_spec U A hθ
  refine ⟨⟨hu.2, fun G hG => ?_, fun G hG => ?_⟩, hu⟩
  · rw [mem_ideal_iff] at hG ⊢
    rw [← hact, hG, map_zero]
  · obtain ⟨y, hyC, hy⟩ := hG
    refine ⟨seriesAction U θ (A.grp.iso θ hθ) y, ?_, ?_⟩
    · exact normal_invariantField U A n hθ ⟨y, y.2.1⟩ hyC
    · rw [← hact, ← hy]; rfl

lemma fixes_extension {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.E n) :
    ∀ G ∈ extensionCoefficientBound U (A.E n) hι, substitution (representation U A θ) G - G ∈ U.I := by
  intro G hG
  obtain ⟨y, hyC, hy⟩ := hG
  rw [mem_ideal_iff, map_sub, ← (hom_spec U A (A.le n hθ)).2, ← hy, sub_eq_zero]
  have h := (mem_completion U (A.E n) ⟨y, y.2.1⟩).1 hyC θ hθ
  have h2 : ((θ ⟨y, y.2.1⟩ : U.AA) : P) = y := congrArg (fun z : U.AA => (z : P)) h
  have h' : seriesAction U θ (A.grp.iso θ (A.le n hθ)) y = y := Subtype.ext h2
  change reduction U (seriesAction U θ _ y) = reduction U y
  rw [h']

lemma mem_extension_of_fixes_closure [Infinite (residue U.K')] {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (h : ∀ G ∈ extensionCoefficientBound U (A.E n) hι, substitution (representation U A θ) G - G ∈ U.I) : θ ∈ A.E n := by
  apply mem_extension_of_fixes U A n hθ
  intro y hy
  obtain ⟨Gb, hGb⟩ := residue_mem_range U y
  have hGbC : Gb ∈ extensionCoefficientBound U (A.E n) hι := ⟨y, hy, hGb.symm⟩
  have := h Gb hGbC
  rw [mem_ideal_iff, map_sub, sub_eq_zero, ← (hom_spec U A hθ).2] at this
  rw [← hGb, this]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
