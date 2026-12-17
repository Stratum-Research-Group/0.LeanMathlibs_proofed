import Desingularization.SemistableReduction.WeightedGaussCompletion.SeparableGenerators
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames IntermediateField

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_norm_eq_with_pPowRoots {E Kb : Type u} [NormedField E] [NormedField Kb] (F : TriangularFrame p E) (T : E →+* Kb)
    (hT : ∀ x, ‖T x‖ = ‖x‖) (K'' : Subfield Kb) (hP : ∀ x ∈ F.P, T x ∈ K'') :
    ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K'', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K'', y ^ p ^ e = x := by
  intro r hr
  obtain ⟨a, ha, har⟩ := F.onto r hr
  refine ⟨T a, hP a ha, by rw [hT, har], fun e => ?_⟩
  have : ∃ y ∈ F.P, y ^ p ^ e = a := by
    induction e with
    | zero => exact ⟨a, ha, by simp⟩
    | succ e ih =>
      obtain ⟨y, hy, hye⟩ := ih
      obtain ⟨w, hw, hwp⟩ := F.perf y hy
      exact ⟨w, hw, by rw [← hye, ← hwp, ← pow_mul, ← pow_succ']⟩
  obtain ⟨y, hy, hye⟩ := this
  exact ⟨T y, hP y hy, by rw [← map_pow, hye]⟩

theorem exists_simpleRoot_generator_and_close_lowerTriangular_matrix (hDistanceBoundOfWound : DistanceBoundOfWound.{u} p) (hTens : TensorNormFromSeparable.{u} p) (hUn : SeparableSubextensionUnramified.{u} p) (hPB : OrthonormalPBasisTransfer.{u} p)
    (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (F : TriangularFrame p E) (T : E →+* Kb) (K'' Kc : Subfield Kb)
    (j e e' : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (b : Fin e' → Kb) (θ₀ : Kb)
    (hwd : IsWound (initialReductions F.M F.I)) (hT : ∀ x, ‖T x‖ = ‖x‖) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K'')
    (hP : ∀ x ∈ F.P, T x ∈ K'') (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u'')
    (hus : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u'' a : Kb)) s))
    (hTu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (F.u a)) b))
    (hKc : (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb))
    (hsep : IsSeparable Kc θ₀) (hB : ∀ x ∈ F.B, T x ∈ Kc ⊔ Subfield.closure {θ₀}) :
    ∃ (θ : Kb) (g : Polynomial Kb), θ₀ ∈ Kc ⊔ Subfield.closure {θ} ∧ g.Monic ∧
      (∀ i, g.coeff i ∈ K'' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1) ∧ g.eval θ = 0 ∧
      ‖(Polynomial.derivative g).eval θ‖ = 1 ∧ IsClosed ((Kc ⊔ Subfield.closure {θ} : Subfield Kb) : Set Kb) ∧
      (∀ x ∈ Kc ⊔ Subfield.closure {θ}, IsSeparable Kc x) ∧
      ∀ ρ : ℝ, 1 < ρ → ∃ M', IsLowerTriangularWithDiagIn (Kc ⊔ Subfield.closure {θ}) (fun a => T (F.M a a)) M' ∧
        MatrixDistLe M' (F.M.map T) ρ := by
  haveI : CharP Kb p := charP_of_injective_ringHom T.injective p
  have hvals := exists_norm_eq_with_pPowRoots F T hT K'' hP
  have hK''c : ∀ x ∈ K'', x ∈ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]; exact subset_closure ((le_sup_left : K'' ≤ K'' ⊔ Subfield.closure (Set.range s)) hx)
  have hsc : ∀ i, s i ∈ Kc := fun i => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_right : Subfield.closure (Set.range s) ≤ K'' ⊔ _) (Subfield.subset_closure ⟨i, rfl⟩))
  have hnt : ∃ x ∈ Kc, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    obtain ⟨x, hx, hx2, -⟩ := hvals 2 (by norm_num)
    exact ⟨x, hK''c x hx, fun h => by rw [h, norm_zero] at hx2; norm_num at hx2, by rw [hx2]; norm_num⟩
  have hcl : IsClosed (Kc : Set Kb) := by rw [hKc]; exact isClosed_closure
  let zS : Fin j ⊕ Fin e → Kc := fun i => ⟨Sum.elim (fun a => (u'' a : Kb)) s i, by
    rcases i with a | a
    · exact hK''c _ (u'' a).2
    · exact hsc a⟩
  have hzS := (hPB.2.2.1 Kb K'' Kc j e u'' s zS hu hus hKc (fun i => rfl)).1
  let z : Fin (j + e) → Kc := zS ∘ finSumFinEquiv.symm
  have hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z := orthoPBasis_comp_equiv finSumFinEquiv.symm zS hzS
  have hzc : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (z i : Kb)) :=
    orthoPBasis_comp_equiv finSumFinEquiv.symm (Sum.elim (fun a => (u'' a : Kb)) s) hus
  let I0 := adjoin Kc {θ₀}
  haveI : FiniteDimensional Kc I0 := adjoin.finiteDimensional hsep.isIntegral
  haveI : Algebra.IsSeparable Kc I0 := (isSeparable_adjoin_simple_iff_isSeparable Kc Kb).2 hsep
  have hcl0 : IsClosed (I0.toSubfield : Set Kb) := isClosed_of_finiteDimensional Kc hcl hnt I0
  have hle0 : Kc ≤ I0.toSubfield := fun x hx => I0.algebraMap_mem ⟨x, hx⟩
  have hsep0 : ∀ x ∈ I0.toSubfield, IsSeparable Kc x := fun x hx => isSeparable_of_mem Kc I0 hx
  have hz0 := hPB.2.1 Kb Kc I0.toSubfield (j + e) z hle0 hz hzc hsep0
  have hBP : ∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ I0.toSubfield := by
    rintro x (hx | hx)
    · have := hB x hx
      rwa [← adjoin_toSubfield_eq_sup_closure] at this
    · exact hle0 (hK''c _ (hP x hx))
  obtain ⟨θ₁, K1', hsep1, hK1', happ⟩ := hTens E Kb F T I0.toSubfield e' (j + e) b _ (hDistanceBoundOfWound E F hwd e')
    hT hcl0 hBP hz0 hzc hTu
  have hsep1' : IsSeparable Kc θ₁ := isSeparable_of_isSeparable_over_adjoin Kc hsep hsep1
  obtain ⟨θ₂, hsep2, he2⟩ := exists_isSeparable_adjoin_eq_adjoin_pair Kc hsep hsep1'
  obtain ⟨θ, g, heq, hmon, hco, hev, hder⟩ := hUn Kb K'' Kc j e u'' s θ₂ hsph hvals hu hus hKc hsep2
  let E' := adjoin Kc {θ₀, θ₁}
  have hK1 : Kc ⊔ Subfield.closure {θ} = E'.toSubfield := by
    rw [heq, ← adjoin_toSubfield_eq_sup_closure, he2]
  haveI : Algebra.IsSeparable Kc E' := isSeparable_adjoin_pair_of_isSeparable Kc Kb hsep hsep1'
  haveI : FiniteDimensional Kc E' := by
    refine finiteDimensional_adjoin fun y hy => ?_
    rcases hy with rfl | hy
    · exact hsep.isIntegral
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact hsep1'.isIntegral
  have hle1 : K1' ≤ E'.toSubfield := by
    rw [hK1']
    refine sup_le ?_ ?_
    · intro x hx
      exact adjoin.mono Kc {θ₀} {θ₀, θ₁} (by simp) hx
    · rw [Subfield.closure_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx; rw [hx]
      exact subset_adjoin Kc {θ₀, θ₁} (by simp)
  refine ⟨θ, g, ?_, hmon, hco, hev, hder, ?_, ?_, ?_⟩
  · rw [hK1]; exact subset_adjoin Kc {θ₀, θ₁} (by simp)
  · rw [hK1]; exact isClosed_of_finiteDimensional Kc hcl hnt E'
  · rw [hK1]; exact fun x hx => isSeparable_of_mem Kc E' hx
  · intro ρ hρ
    obtain ⟨M', hM', hW⟩ := happ ρ hρ
    refine ⟨M', ⟨hM'.1, hM'.2.1, fun a l => ?_⟩, hW⟩
    rw [hK1]; exact hle1 (hM'.2.2 a l)

end Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius
