import Desingularization.SemistableReduction.InitialFrames.MapAlongIsometry
import Desingularization.CompleteValuedFields.AmalgamationDefs
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

theorem hasResiduePolydisc_mapAlongIsometry {ι : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} {E₁ E : BigIsometricExtension k P}
    (f : E₁.Q →ₐ[k] E.Q) (hf : ∀ x, ‖f x‖ = ‖x‖) (gi : P →ₐ[k] E.Q) (hgi : ∀ x, ‖gi x‖ = ‖x‖)
    (hfgi : ∀ c, f (E₁.i c) = gi c) (η : K →ₐ[k] E.Q) (hη : ∀ h, gi (ι h) = η h)
    {Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} {H : PolydiscHull (E₁.i.comp ι) M B₀ m} {Ψ₁ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E₁.Q}
    {Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q} (hΨ : IsUniversalPolydisc ι M B₀ Ψ) (hΨ₁ : ∀ h, Ψ₁ h = map (E₁.i : P →+* E₁.Q) (Ψ h))
    (hO : HasResiduePolydisc H Ψ₁) (hΨ' : IsUniversalPolydisc η M B₀ Ψ')
    (hη' : ∀ h, f ((E₁.i.comp ι) h) = η h) : HasResiduePolydisc (mapAlongIsometry H f hf η hη') Ψ' := by
  have hnorm : ∀ h : K, ‖η h‖ = ‖ι h‖ := fun h => by rw [← hη, hgi]
  obtain ⟨σ, hσ, hσeq⟩ := hΨ.max (extensionOfIsometry E.big gi hgi) m Ψ'
    (fun h => by rw [hΨ'.const h]; exact (hη h).symm)
    (fun h I => (hΨ'.contr h I).trans (hnorm h).le)
    (fun h hB => by rw [hΨ'.base h hB]; exact congrArg C (hη h).symm)
  obtain ⟨τ, hτ, hτeq⟩ := hΨ'.max (extensionOfIsometry E.big (AlgHom.id k E.Q) (fun _ => rfl)) m
    ((mapAlgHom (σ := Fin m) gi).comp Ψ)
    (fun h => by
      show constantCoeff (map (gi : P →+* E.Q) (Ψ h)) = η h
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hΨ.const]
      exact hη h)
    (fun h I => by
      show ‖coeff I (map (gi : P →+* E.Q) (Ψ h))‖ ≤ ‖η h‖
      rw [coeff_map]; exact ((hgi _).trans_le (hΨ.contr h I)).trans (hnorm h).ge)
    (fun h hB => by
      show map (gi : P →+* E.Q) (Ψ h) = C (η h)
      rw [hΨ.base h hB, map_C]; exact congrArg C (hη h))
  have hid : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q,
      map ((extensionOfIsometry E.big (AlgHom.id k E.Q) (fun _ => rfl)).i : E.Q →+* E.Q) F = F := fun F => by
    ext n; simp only [coeff_map]; rfl
  obtain ⟨y, hy, -⟩ := hΨ'.et
  have hF : ∀ l, Ψ' (y l) = subst σ (subst τ (Ψ' (y l))) := fun l => by
    have h2 := hτeq (y l)
    rw [hid] at h2
    rw [← h2]
    exact hσeq (y l)
  obtain ⟨c₁, hc₁, hc₁0, hc₁eq⟩ := hO
  obtain ⟨hA, hA0⟩ := isAutomorphism_subst_of_eq_subst_subst (isAutomorphism_map_of_isometry (f : E₁.Q →+* E.Q) hf hc₁) (constantCoeff_map_eq_zero _ hc₁0)
    (fun a => (hσ a).1) (fun a => (hσ a).2) (fun a => (hτ a).1) (fun a => (hτ a).2) hF hy.1
  refine ⟨_, hA, hA0, fun h => ?_⟩
  have hS0 := hasSubst_of_constantCoeff_zero hc₁0
  have hS1 := hasSubst_of_constantCoeff_zero (constantCoeff_map_eq_zero (f : E₁.Q →+* E.Q) hc₁0)
  have hS2 := hasSubst_of_constantCoeff_zero fun a => (hσ a).2
  calc subst (fun l => subst σ (map (f : E₁.Q →+* E.Q) (c₁ l))) ((mapAlongIsometry H f hf η hη').ex h)
      = subst σ (subst (fun l => map (f : E₁.Q →+* E.Q) (c₁ l))
          (map (f : E₁.Q →+* E.Q) (H.ex h))) := (subst_comp_subst_apply hS1 hS2 _).symm
    _ = subst σ (map (f : E₁.Q →+* E.Q) (subst c₁ (H.ex h))) := by rw [map_subst hS0]
    _ = subst σ (map (f : E₁.Q →+* E.Q) (map (E₁.i : P →+* E₁.Q) (Ψ h))) := by rw [hc₁eq, hΨ₁]
    _ = subst σ (map ((extensionOfIsometry E.big gi hgi).i : P →+* E.Q) (Ψ h)) := by
      congr 1; ext n; simp only [coeff_map]; exact hfgi _
    _ = Ψ' h := (hσeq h).symm

theorem exists_hasResiduePolydisc_of_isometric_conj {ι : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} {E₁ E : BigIsometricExtension k P}
    (e : E₁.Q →ₐ[k] E.Q) (he : ∀ x, ‖e x‖ = ‖x‖) (hec : ∀ c, e (E₁.i c) = E.i c)
    (g : E.Q ≃ₐ[k] E.Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (η : K →ₐ[k] E.Q) (hgη : ∀ h, g (E.i (ι h)) = η h)
    {Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} {H : PolydiscHull (E₁.i.comp ι) M B₀ m} {Ψ₁ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E₁.Q}
    {Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q} (hΨ : IsUniversalPolydisc ι M B₀ Ψ) (hΨ₁ : ∀ h, Ψ₁ h = map (E₁.i : P →+* E₁.Q) (Ψ h))
    (hO : HasResiduePolydisc H Ψ₁) (hΨ' : IsUniversalPolydisc η M B₀ Ψ') : ∃ H' : PolydiscHull η M B₀ m, HasResiduePolydisc H' Ψ' := by
  have hf : ∀ x, ‖((g : E.Q →ₐ[k] E.Q).comp e) x‖ = ‖x‖ := fun x => by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hg, he]
  have hgi : ∀ x, ‖((g : E.Q →ₐ[k] E.Q).comp E.i) x‖ = ‖x‖ := fun x => by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hg, E.iso]
  have hfgi : ∀ c, ((g : E.Q →ₐ[k] E.Q).comp e) (E₁.i c) = ((g : E.Q →ₐ[k] E.Q).comp E.i) c :=
    fun c => by rw [AlgHom.comp_apply, AlgHom.comp_apply, hec]
  have hη : ∀ h, ((g : E.Q →ₐ[k] E.Q).comp E.i) (ι h) = η h := fun h => by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hgη]
  have hη' : ∀ h, ((g : E.Q →ₐ[k] E.Q).comp e) ((E₁.i.comp ι) h) = η h := fun h => by
    rw [AlgHom.comp_apply E₁.i, hfgi, hη]
  exact ⟨_, hasResiduePolydisc_mapAlongIsometry _ hf _ hgi hfgi η hη hΨ hΨ₁ hO hΨ' hη'⟩

theorem exists_common_isometric_extension (hA : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hB : UniversalPolydiscs.ExistsBigExtension k) (Ea Eb : BigIsometricExtension k P) :
    ∃ (E₁ : BigIsometricExtension k P) (fa : Ea.Q →ₐ[k] E₁.Q) (fb : Eb.Q →ₐ[k] E₁.Q), (∀ x, ‖fa x‖ = ‖x‖) ∧
      (∀ x, ‖fb x‖ = ‖x‖) ∧ (∀ c, fa (Ea.i c) = E₁.i c) ∧ (∀ c, fb (Eb.i c) = E₁.i c) := by
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomp⟩ :=
    hA P Ea.Q Eb.Q (Ea.i : P →+* Ea.Q) (Eb.i : P →+* Eb.Q) (fun x => ⟨Ea.iso x, Eb.iso x⟩)
  letI : Algebra k S := (f₁.comp (algebraMap k Ea.Q)).toAlgebra
  have hc : ∀ x, f₂ (Eb.i x) = f₁ (Ea.i x) := fun x =>
    (congrArg (fun F : P →+* S => F x) hcomp).symm
  let fa : Ea.Q →ₐ[k] S := { f₁ with commutes' := fun c => rfl }
  have hfb : ∀ c, f₂ (algebraMap k Eb.Q c) = algebraMap k S c := fun c => by
    show f₂ (algebraMap k Eb.Q c) = f₁ (algebraMap k Ea.Q c)
    rw [← Eb.i.commutes, ← Ea.i.commutes]; exact hc _
  let fb : Eb.Q →ₐ[k] S := { f₂ with commutes' := hfb }
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k S c‖ = 1 := fun c hc0 => by
    show ‖f₁ (algebraMap k Ea.Q c)‖ = 1
    rw [hf₁]; exact Ea.big.triv c hc0
  obtain ⟨Q, _, _, _, i, hQ, hi, -⟩ := hB S htriv 0
  refine ⟨extensionOfIsometry hQ ((i.comp fa).comp Ea.i) (fun x => ?_), i.comp fa, i.comp fb, fun x => ?_,
    fun x => ?_, fun c => rfl, fun c => ?_⟩
  · show ‖i (f₁ (Ea.i x))‖ = ‖x‖
    rw [hi, hf₁, Ea.iso]
  · show ‖i (f₁ x)‖ = ‖x‖
    rw [hi, hf₁]
  · show ‖i (f₂ x)‖ = ‖x‖
    rw [hi, hf₂]
  · show i (f₂ (Eb.i c)) = i (f₁ (Ea.i c))
    rw [hc]

end

end Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation
