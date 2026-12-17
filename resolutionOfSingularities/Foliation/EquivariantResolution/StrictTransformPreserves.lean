import Mathlib
import Foliation.EquivariantResolution.BlowupLiftStatements
import Foliation.EquivariantResolution.DerivationSheafStatement
import Foliation.EquivariantResolution.DerivationLiftLocalIsoStatement
import Foliation.EquivariantResolution.BlowupLift
import Foliation.EquivariantResolution.DerivationSheaf
import Foliation.EquivariantResolution.DerivationLiftLocalIso

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement

section

variable {k : Type u} [Field k] {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}

noncomputable def supDerImage (θ : SchemeDerivation k Y q) (K : Y.IdealSheafData) : Y.IdealSheafData where
  ideal U := K.ideal U ⊔ Ideal.span (θ.der U '' K.ideal U)
  map_ideal_basicOpen U f := by
    let D := Y.affineBasicOpen f
    have hDU : D.1 ≤ U.1 := Y.basicOpen_le f
    let ρ : Γ(Y, U.1) →+* Γ(Y, D.1) := (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom
    have hK : (K.ideal U).map ρ = K.ideal D := K.map_ideal_basicOpen U f
    have hθ : ∀ a, ρ (θ.der U a) = θ.der D (ρ a) := fun a => (θ.map_restrict U D hDU a).symm
    show (K.ideal U ⊔ Ideal.span (θ.der U '' K.ideal U)).map ρ =
      K.ideal D ⊔ Ideal.span (θ.der D '' K.ideal D)
    rw [Ideal.map_sup, Ideal.map_span, hK]
    apply le_antisymm
    · refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [hθ]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨ρ a, hK ▸ Ideal.mem_map_of_mem ρ ha, rfl⟩)
    · refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
      rintro _ ⟨y, hy, rfl⟩
      letI := Hironaka.sectionsAlgebra k q D.1
      obtain ⟨Dd, hDd⟩ := θ.isDerivation D
      rw [← hK, Ideal.map] at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, ha, rfl⟩ := hz
        rw [← hθ]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
      | zero => rw [← hDd, map_zero]; exact zero_mem _
      | add x z _ _ ihx ihz => rw [← hDd, map_add, hDd]; exact add_mem ihx ihz
      | smul c z hz ih =>
        have hzK : z ∈ K.ideal D := by rw [← hK, Ideal.map]; exact hz
        have e1 : θ.der D (c • z) = c * θ.der D z + z * θ.der D c := by
          rw [← hDd, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have h2 : c * θ.der D z + z * θ.der D c ∈
            K.ideal D ⊔ Ideal.span (ρ '' (θ.der U '' K.ideal U)) :=
          add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hzK))
        exact Eq.mpr (congrArg (fun x => x ∈ K.ideal D ⊔ Ideal.span (ρ '' (θ.der U '' K.ideal U))) e1) h2

theorem preserves_ker_of_app_der_eq_zero (θ : SchemeDerivation k Y q) {S : Scheme.{u}} (f : S ⟶ Y)
    (H : ∀ (U : Y.affineOpens) (a : Γ(Y, U.1)), a ∈ f.ker.ideal U →
      (f.app U.1).hom (θ.der U a) = 0) :
    θ.Preserves f.ker := by
  have hle : supDerImage θ f.ker ≤ f.ker := by
    show supDerImage θ f.ker ≤ Scheme.IdealSheafData.ofIdeals _
    rw [Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    refine sup_le (f.ideal_ker_le U) (Ideal.span_le.mpr ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact H U a ha
  intro U a ha
  exact hle U (Ideal.mem_sup_right (Ideal.subset_span ⟨a, ha, rfl⟩))

theorem germ_der_eq_zero_of_germ_eq_zero (θ : SchemeDerivation k Y q) (V : Y.affineOpens) (s : Γ(Y, V.1)) (z : Y)
    (hz : z ∈ V.1) (h : Y.presheaf.germ V.1 z hz s = 0) :
    Y.presheaf.germ V.1 z hz (θ.der V s) = 0 := by
  obtain ⟨W, hzW, iU, iV, hW⟩ := Y.presheaf.germ_eq z hz hz s 0 (by rw [h, map_zero])
  obtain ⟨W', hW', hzW', hW'W⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hzW
  let W'' : Y.affineOpens := ⟨W', hW'⟩
  have hW''V : W''.1 ≤ V.1 := hW'W.trans iU.le
  have h0 : (Y.presheaf.map (homOfLE hW''V).op).hom s = 0 := by
    have : Y.presheaf.map (homOfLE hW''V).op =
        Y.presheaf.map iU.op ≫ Y.presheaf.map (homOfLE hW'W).op := by
      rw [← Functor.map_comp]; rfl
    rw [this, CommRingCat.comp_apply, hW, map_zero, map_zero]
  rw [← Y.presheaf.germ_res_apply (homOfLE hW''V) z hzW', ← θ.map_restrict V W'' hW''V, h0]
  letI := Hironaka.sectionsAlgebra k q W''.1
  obtain ⟨D, hD⟩ := θ.isDerivation W''
  rw [← hD, map_zero, map_zero]

end

open EquivariantResolution in

theorem liftPreservesBlowupTransforms_of_preservesComapOfLift_existsUniqueInducedOnSubscheme (hC : PreservesComapOfLift.{u}) (hInd : ExistsUniqueInducedOnSubscheme.{u}) : LiftPreservesBlowupTransforms.{u} := by
  intro k _ X X' p π Z hπ θ θ' hθZ hlift
  have hE : θ'.Preserves (Desingularization.Blowup.exceptionalIdeal π Z) :=
    hC k X X' p (π ≫ p) π θ θ' Z hlift hθZ
  refine ⟨hE, ?_, ?_⟩
  · intro W W' m hW heq
    have hWc : θ'.Preserves (W.comap π) := hC k X X' p (π ≫ p) π θ θ' W hlift hW
    rw [← heq] at hWc
    exact preservedOfEffectiveCartierPowMulPreserved k X' (π ≫ p) θ' (Desingularization.Blowup.exceptionalIdeal π Z) W' m hπ.1 hE hWc
  · intro J hJ
    have hJ' : θ'.Preserves (J.comap π) := hC k X X' p (π ≫ p) π θ θ' J hlift hJ
    obtain ⟨θbar, hθbar, -⟩ := hInd k X' (π ≫ p) θ' (J.comap π) hJ'
    let i := (J.comap π).subschemeι
    let O := Desingularization.Blowup.strictTransformOpens π Z J
    apply preserves_ker_of_app_der_eq_zero θ' (Desingularization.Blowup.strictTransformImmersion π Z J)
    intro U a ha
    have ha0 := (Desingularization.Blowup.strictTransformImmersion π Z J).ideal_ker_le U ha
    rw [RingHom.mem_ker] at ha0
    have happ' : ∀ x, ((Desingularization.Blowup.strictTransformImmersion π Z J).app U.1).hom x =
        (O.ι.app (i ⁻¹ᵁ U.1)).hom ((i.app U.1).hom x) := fun x =>
      (congrArg (fun φ => φ.hom x) (Scheme.Hom.comp_app O.ι i U.1)).trans (CommRingCat.comp_apply _ _ x)
    rw [happ'] at ha0 ⊢
    have hV : IsAffineOpen (i ⁻¹ᵁ U.1) := U.2.preimage i
    let V : (J.comap π).subscheme.affineOpens := ⟨_, hV⟩
    have hl := hθbar U V le_rfl a
    have happLE : i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl = i.app U.1 := (Scheme.Hom.app_eq_appLE i).symm
    rw [happLE] at hl
    rw [← hl]
    set s := (i.app U.1).hom a
    apply TopCat.Presheaf.section_ext O.toScheme.sheaf
    intro y hy
    have hy' : O.ι y ∈ i ⁻¹ᵁ U.1 := hy
    have h1 := Scheme.Hom.germ_stalkMap_apply O.ι (i ⁻¹ᵁ U.1) y hy' s
    have h1' := Scheme.Hom.germ_stalkMap_apply O.ι (i ⁻¹ᵁ U.1) y hy' (θbar.der V s)
    have h0 := congrArg (O.toScheme.presheaf.germ (O.ι ⁻¹ᵁ i ⁻¹ᵁ U.1) y hy).hom ha0
    have h1z : (O.ι.stalkMap y).hom
        ((J.comap π).subscheme.presheaf.germ (i ⁻¹ᵁ U.1) (O.ι y) hy' s) = 0 :=
      (h1.trans h0).trans (map_zero _)
    have hs : (J.comap π).subscheme.presheaf.germ (i ⁻¹ᵁ U.1) (O.ι y) hy' s = 0 := by
      have h2 := congrArg (inv (O.ι.stalkMap y)).hom h1z
      rwa [← CommRingCat.comp_apply, IsIso.hom_inv_id, CommRingCat.id_apply, map_zero] at h2
    have h3 := germ_der_eq_zero_of_germ_eq_zero θbar V s (O.ι y) hy' hs
    exact h1'.symm.trans ((congrArg (O.ι.stalkMap y).hom h3).trans
      ((map_zero _).trans (map_zero _).symm))

theorem liftPreservesBlowupTransforms : LiftPreservesBlowupTransforms.{u} := liftPreservesBlowupTransforms_of_preservesComapOfLift_existsUniqueInducedOnSubscheme preservesComapOfLift existsUniqueInducedOnSubscheme

end Foliation.EquivariantResolution
