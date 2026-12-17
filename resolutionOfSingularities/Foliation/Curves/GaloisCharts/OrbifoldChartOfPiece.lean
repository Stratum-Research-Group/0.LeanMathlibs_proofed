import Foliation.Curves.GaloisCharts.GaloisChartOfPiece

open AlgebraicGeometry CategoryTheory

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

theorem exists_orbifoldChart_smooth_logCanonical (h7 : ExistsAbelianEtaleQuotientChart.{u})
    (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L] (D : Derivation k K K)
    (m : ℕ) (G : K) (g ζ : L) (hm : 0 < m) (hG : G ≠ 0) (hg : g ^ m = algebraMap K L G)
    (hζ : IsPrimitiveRoot ζ m) (hadj : IntermediateField.adjoin K {g, ζ} = ⊤)
    (DL : Derivation k L L) (hDL : ∀ c : K, DL (algebraMap K L c) = algebraMap K L (D c)) (u : L) (hu : u ≠ 0)
    (Bs : Subalgebra k L) (hfg : Bs.FG) (hfrac : HasFractionField k Bs) (hsm : Algebra.Smooth k Bs) (hζB : ζ ∈ Bs)
    (hgal : ∀ σ : L ≃ₐ[K] L, Bs.map (σ.restrictScalars k).toAlgHom = Bs)
    (θ : Derivation k Bs Bs) (hθ : GeneratesSaturation (u • DL) θ)
    (hlc : ∀ p : Ideal Bs, p.IsMaximal → LogCanonicalAt θ p) :
    ∃ (Γ : Type u) (_ : CommGroup Γ) (_ : Finite Γ) (_ : MulSemiringAction Γ Bs) (_ : SMulCommClass Γ k Bs)
      (ψ : comapBaseField k K Bs →+* FixedPoints.subring Bs Γ),
      ψ.Etale ∧
      (∀ c : k, ((ψ (algebraMap k (comapBaseField k K Bs) c) : FixedPoints.subring Bs Γ) : Bs) = algebraMap k Bs c) ∧
      (∀ P : Ideal (comapBaseField k K Bs), P.IsPrime →
        ∃ Q : Ideal (FixedPoints.subring Bs Γ), Q.IsPrime ∧ Q.comap ψ = P) ∧
      Algebra.Smooth k Bs ∧ Algebra.FiniteType k Bs ∧
        letI := specFunctionFieldAlgebra Bs
        letI := specFunctionFieldKAlgebra k Bs
        ∃ (κ : K →+* (Spec (.of Bs)).functionField)
          (Dt : Derivation k (Spec (.of Bs)).functionField (Spec (.of Bs)).functionField)
          (θ' : Derivation k Bs Bs),
          (∀ a : comapBaseField k K Bs, κ (a : K) =
            algebraMap Bs (Spec (.of Bs)).functionField ((ψ a : FixedPoints.subring Bs Γ) : Bs)) ∧
          (∀ a, Dt (κ a) = κ (D a)) ∧
          GeneratesSaturation Dt θ' ∧
          ∀ p : Ideal Bs, p.IsMaximal → LogCanonicalAt θ' p := by
  obtain ⟨Γ, i1, i2, i3, i4, ψ, hψe, hψc, hψs⟩ := h7 k K L m G g ζ hm hG hg hζ hadj Bs hfg hfrac hsm hζB hgal
  refine ⟨Γ, i1, i2, i3, i4, ψ, hψe, ?_, fun P hP => hψs P hP, hsm, (Subalgebra.fg_iff_finiteType Bs).1 hfg, ?_⟩
  · intro c
    apply Subtype.val_injective
    rw [hψc]
    change algebraMap K L (algebraMap k K c) = algebraMap k L c
    rw [← IsScalarTower.algebraMap_apply]
  · letI := specFunctionFieldAlgebra Bs
    letI := specFunctionFieldKAlgebra k Bs
    have he : ∀ c : k, toFunctionFieldSpec k Bs hfrac (algebraMap k L c) = algebraMap k (Spec (.of Bs)).functionField c :=
      toFunctionFieldSpec_algebraMap k Bs hfrac
    refine ⟨(toFunctionFieldSpec k Bs hfrac).toRingHom.comp (algebraMap K L), transportDerivation k (toFunctionFieldSpec k Bs hfrac) he DL, θ, ?_, ?_, ?_,
      hlc⟩
    · intro a
      rw [RingHom.comp_apply, ← hψc a]
      exact toFunctionFieldSpec_coe k Bs hfrac _
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change transportDerivation k (toFunctionFieldSpec k Bs hfrac) he DL (toFunctionFieldSpec k Bs hfrac (algebraMap K L a)) =
        toFunctionFieldSpec k Bs hfrac (algebraMap K L (D a))
      rw [transportDerivation_apply, hDL]
    · refine generatesSaturation_transportDerivation k (toFunctionFieldSpec k Bs hfrac) (toFunctionFieldSpec_coe k Bs hfrac) (u • DL) (transportDerivation k (toFunctionFieldSpec k Bs hfrac) he DL)
        u⁻¹ (inv_ne_zero hu) (fun x => ?_) θ hθ
      rw [transportDerivation_apply, Derivation.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

end Foliation.Curves.GaloisCharts
