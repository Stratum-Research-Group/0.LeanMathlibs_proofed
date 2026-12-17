import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.EtaleLiftsOfStandardSmooth
open MvPolynomial

universe u

section

section

variable {S : Type u} [CommRing S] (I : Ideal S) {B : Type u} [CommRing B] [Algebra (S ⧸ I) B]
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
variable {P : Algebra.SubmersivePresentation (S ⧸ I) B ι σ} {u₀ : MvPolynomial ι S}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.ker_le_ker_reducedPolyToLifted : P.ker ≤ RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted I (P := P) (u₀ := u₀)) := by
  rw [← P.span_range_relation_eq_ker, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.map_liftedRelation I P j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted_map]
  have : Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelation I P j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inl j, rfl⟩)
  rw [this, map_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod : B →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀ ⧸ I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)) :=
  (Ideal.Quotient.lift P.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted I) (fun _ ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.ker_le_ker_reducedPolyToLifted I ha)).comp
    (P.quotientEquiv.symm : B ≃ₐ[P.Ring] P.Quotient).toRingEquiv.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod_algebraMap (x : P.Ring) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (u₀ := u₀) (algebraMap P.Ring B x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted I (P := P) (u₀ := u₀) x := by
  have h : P.quotientEquiv.symm (algebraMap P.Ring B x) = Ideal.Quotient.mk P.ker x :=
    P.quotientEquiv.symm_apply_eq.mpr (P.quotientEquiv_mk x).symm
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod, RingHom.comp_apply]
  erw [h]
  rfl

variable {u : B} (hu : IsUnit u) (hu₀ : aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) u₀) = u)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_C (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (C s) = algebraMap P.Ring B (C (Ideal.Quotient.mk I s)) := by
  rw [Algebra.Generators.algebraMap_apply, aeval_C]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_X_inl (i : ι) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (X (Sum.inl i)) = algebraMap P.Ring B (X i) := by
  rw [Algebra.Generators.algebraMap_apply, aeval_X]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget_targetToLiftedMod (b : B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget I hu hu₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I b) = b := by
  obtain ⟨x, rfl⟩ := P.algebraMap_surjective b
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod_algebraMap]
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget I hu hu₀).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted I) = algebraMap P.Ring B := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted, eval₂Hom_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedBaseToLifted, Ideal.Quotient.lift_mk]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget_mk_mk I hu hu₀ (C s)).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_C I hu s)
    · rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted, eval₂Hom_X', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget_mk_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_X_inl]
  exact congrArg (fun f => f x) this

include hu₀ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod_comp_evalLifted : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu) =
    (Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)))).comp (Ideal.Quotient.mk _) := by
  have hC : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (C s)) =
      Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀))) (Ideal.Quotient.mk _ (C s)) := by
    intro s
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod_algebraMap]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted, eval₂Hom_C]
    rfl
  have hX : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (X (Sum.inl i))) =
      Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀))) (Ideal.Quotient.mk _ (X (Sum.inl i))) := by
    intro i
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_X_inl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod_algebraMap]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted]
  have hR : ∀ q : MvPolynomial ι S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (rename Sum.inl q)) =
      Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀))) (Ideal.Quotient.mk _ (rename Sum.inl q)) := by
    intro q
    have : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu)).comp (rename (Sum.inl : ι → ι ⊕ Unit) (R := S)).toRingHom =
        ((Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)))).comp (Ideal.Quotient.mk _)).comp
          (rename (Sum.inl : ι → ι ⊕ Unit) (R := S)).toRingHom :=
      MvPolynomial.ringHom_ext (fun s => by simpa using hC s) (fun i => by simpa using hX i)
    exact congrArg (fun f => f q) this
  refine MvPolynomial.ringHom_ext (fun s => hC s) (fun i => ?_)
  rcases i with i | i
  · exact hX i
  · obtain ⟨⟩ := i
    set y := Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)))
      (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀)))
    have h1 : Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)))
        (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (X (Sum.inr ()))) * y = 1 := by
      rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.mk_inverse_mul_liftedJacobian, map_one]
    have hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀)) = P.jacobian * u := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_rename, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.aeval_map_liftedJacobian, hu₀]
    have hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (X (Sum.inr ())) * (P.jacobian * u) = 1 := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted, eval₂Hom_X', Sum.elim_inr]
      exact (P.jacobian_isUnit.mul hu).val_inv_mul
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (X (Sum.inr ()))) * y = 1 := by
      rw [show y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀))) from (hR _).symm, ← map_mul, hJ, hw,
        map_one]
    simp only [RingHom.comp_apply]
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (X (Sum.inr ())))
        = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (X (Sum.inr ()))) * (Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)))
            (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (X (Sum.inr ()))) * y) := by rw [h1, mul_one]
      _ = Ideal.Quotient.mk (I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)))
            (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (X (Sum.inr ()))) *
            (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (X (Sum.inr ()))) * y) := by ring
      _ = _ := by rw [h2, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod_liftedModToTarget (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀ ⧸ I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget I hu hu₀ q) = q := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget_mk_mk]
  exact congrArg (fun f => f q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod_comp_evalLifted I hu hu₀)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.exists_etale_lift_of_standardSmooth {S : Type u} [CommRing S] (I : Ideal S) (B : Type u) [CommRing B] [Algebra (S ⧸ I) B]
    [Algebra.IsStandardSmooth (S ⧸ I) B] (u : B) (hu : IsUnit u) :
    ∃ (S₁ : Type u) (_ : CommRing S₁) (φ : S →+* S₁) (e : (S₁ ⧸ I.map φ) ≃+* B) (ũ : S₁) (k : ℕ)
      (ψ : MvPolynomial (Fin k) S →+* S₁),
      ψ.comp MvPolynomial.C = φ ∧ ψ.Etale ∧ IsUnit ũ ∧ e (Ideal.Quotient.mk _ ũ) = u ∧
      ∀ s, e (Ideal.Quotient.mk _ (φ s)) = algebraMap (S ⧸ I) B (Ideal.Quotient.mk I s) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth (S ⧸ I) B).out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  obtain ⟨u₀', hu₀'⟩ := P.aeval_val_surjective u
  obtain ⟨u₀, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective u₀'
  have hss : (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)).IsStandardSmooth := RingHom.isStandardSmooth_algebraMap.mpr inferInstance
  obtain ⟨k, ψ, hψC, hψ⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hss
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀, inferInstance, algebraMap S _,
    RingEquiv.ofRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget I hu hu₀') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod I) (RingHom.ext fun b => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget_targetToLiftedMod I hu hu₀' b)
      (RingHom.ext fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.targetToLiftedMod_liftedModToTarget I hu hu₀' q),
    Ideal.Quotient.mk _ (rename Sum.inl u₀), k, ψ, hψC, hψ, ?_, ?_, ?_⟩
  · have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.mk_inverse_mul_liftedJacobian I P u₀
    have hu' : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀))) :=
      (Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact h)).isUnit
    rw [map_mul, map_mul] at hu'
    exact isUnit_of_mul_isUnit_right hu'
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget I hu hu₀' (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (rename Sum.inl u₀))) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget_mk_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_rename, hu₀']
  · intro s
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget_mk_mk I hu hu₀' (C s)).trans ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_C, Algebra.Generators.algebraMap_apply, aeval_C]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.EtaleLiftsOfStandardSmooth
