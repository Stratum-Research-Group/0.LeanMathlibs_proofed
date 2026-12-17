import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace MonoidAlgebraDimension
universe u

open AddMonoidAlgebra

@[instance_reducible] noncomputable def algebraMonoidAlgebraMap (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] : Algebra (AddMonoidAlgebra R M) (AddMonoidAlgebra A M) :=
  (AddMonoidAlgebra.mapRingHom M (algebraMap R A)).toAlgebra

attribute [local instance] algebraMonoidAlgebraMap in
theorem isLocalization_addMonoidAlgebra {R : Type*} [CommRing R] (S : Submonoid R) (A : Type*) [CommRing A] [Algebra R A]
    (M : Type*) [AddCommMonoid M] [IsLocalization S A] :
    IsLocalization (S.map (algebraMap R (AddMonoidAlgebra R M))) (AddMonoidAlgebra A M) := by
  have : IsScalarTower R (AddMonoidAlgebra R M) (AddMonoidAlgebra A M) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change _ = AddMonoidAlgebra.mapRingHom M (algebraMap R A) (AddMonoidAlgebra.single 0 x)
      simp
  exact isLocalizedModule_iff_isLocalization.mp <| (isLocalizedModule_iff_isBaseChange S A _).mpr <|
    .of_equiv (AddMonoidAlgebra.scalarTensorEquiv R A (M := M)).toLinearEquiv fun x ↦ by
      simp; rfl

theorem isNoetherianRing_addMonoidAlgebra (R : Type u) [CommRing R] [IsNoetherianRing R] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (hQ : Q.FG) : IsNoetherianRing (AddMonoidAlgebra R Q) := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  exact Algebra.FiniteType.isNoetherianRing R _

theorem ringKrullDim_addMonoidAlgebra_of_field (K : Type u) [Field K] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q.FG) :
    ringKrullDim (AddMonoidAlgebra K Q) =
      ((Module.finrank ℤ (Submodule.span ℤ (Q : Set (Fin r → ℤ))) : ℕ) : WithBot ℕ∞) := by
  have h := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.monoidPolyDomainKrullDim K Q 0 hQ).2
  rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv _ (Fin 0)).toRingEquiv] at h
  simpa using h

section
variable {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M] (p : Ideal R)

noncomputable def quotientToMonoidAlgebraQuotient : AddMonoidAlgebra R M ⧸ p.map (algebraMap R (AddMonoidAlgebra R M)) →+*
    AddMonoidAlgebra (R ⧸ p) M :=
  Ideal.Quotient.lift _ (mapRingHom M (Ideal.Quotient.mk p)) (by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => mapRingHom M (Ideal.Quotient.mk p) x = 0) ?_
      (by simp) (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun a _ _ h => by simp [h]) hx
    rintro _ ⟨a, ha, rfl⟩
    change mapRingHom M (Ideal.Quotient.mk p) (single 0 a) = 0
    simp [Ideal.Quotient.eq_zero_iff_mem.2 ha])

noncomputable def monoidAlgebraQuotientToQuotient : AddMonoidAlgebra (R ⧸ p) M →+*
    AddMonoidAlgebra R M ⧸ p.map (algebraMap R (AddMonoidAlgebra R M)) :=
  liftNCRingHom (Ideal.Quotient.lift p ((Ideal.Quotient.mk _).comp (algebraMap R _)) (fun a ha => by
      rw [RingHom.comp_apply]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)))
    ((Ideal.Quotient.mk _).toMonoidHom.comp (of R M)) (fun _ _ => Commute.all _ _)

theorem monoidAlgebraQuotientToQuotient_comp_inverse : (monoidAlgebraQuotientToQuotient p).comp (quotientToMonoidAlgebraQuotient p (M := M)) = RingHom.id _ := by
  refine Ideal.Quotient.ringHom_ext (AddMonoidAlgebra.ringHom_ext (fun a => ?_) (fun m => ?_))
  · simp [quotientToMonoidAlgebraQuotient, monoidAlgebraQuotientToQuotient, liftNCRingHom_single, ← one_def, Ideal.Quotient.algebraMap_eq]; rfl
  · simp [quotientToMonoidAlgebraQuotient, monoidAlgebraQuotientToQuotient, liftNCRingHom_single]

theorem monoidAlgebraQuotientToQuotient_single_zero (a : R) : monoidAlgebraQuotientToQuotient p (single 0 (Ideal.Quotient.mk p a)) =
    Ideal.Quotient.mk _ (algebraMap R (AddMonoidAlgebra R M) a) := by
  simp [monoidAlgebraQuotientToQuotient, liftNCRingHom_single, ← one_def, Ideal.Quotient.algebraMap_eq]; rfl

theorem quotientToMonoidAlgebraQuotient_mk (x : AddMonoidAlgebra R M) :
    quotientToMonoidAlgebraQuotient p (Ideal.Quotient.mk _ x) = mapRingHom M (Ideal.Quotient.mk p) x := Ideal.Quotient.lift_mk ..

theorem quotientToMonoidAlgebraQuotient_comp_inverse : (quotientToMonoidAlgebraQuotient p).comp (monoidAlgebraQuotientToQuotient p (M := M)) = RingHom.id _ := by
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) (fun m => ?_)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.comp_apply, monoidAlgebraQuotientToQuotient_single_zero, quotientToMonoidAlgebraQuotient_mk]; simp
  · simp [quotientToMonoidAlgebraQuotient, monoidAlgebraQuotientToQuotient, liftNCRingHom_single]

noncomputable def quotientMapEquiv : AddMonoidAlgebra R M ⧸ p.map (algebraMap R (AddMonoidAlgebra R M)) ≃+*
    AddMonoidAlgebra (R ⧸ p) M :=
  RingEquiv.ofRingHom (quotientToMonoidAlgebraQuotient p) (monoidAlgebraQuotientToQuotient p) (quotientToMonoidAlgebraQuotient_comp_inverse p) (monoidAlgebraQuotientToQuotient_comp_inverse p)

theorem quotientMapEquiv_symm_single_zero (a : R) : (quotientMapEquiv p (M := M)).symm (single 0 (Ideal.Quotient.mk p a)) =
    Ideal.Quotient.mk _ (algebraMap R (AddMonoidAlgebra R M) a) :=
  monoidAlgebraQuotientToQuotient_single_zero p a

end

noncomputable abbrev spanFinrank {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ (Q : Set (Fin r → ℤ)))

theorem height_le_spanFinrank_of_comap_eq_bot {D : Type u} [CommRing D] [IsDomain D] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (hQ : Q.FG) (P : Ideal (AddMonoidAlgebra D Q)) [P.IsPrime]
    (hP : ∀ d : D, d ≠ 0 → algebraMap D (AddMonoidAlgebra D Q) d ∉ P) : P.height ≤ spanFinrank Q := by
  let _ := algebraMonoidAlgebraMap D (FractionRing D) Q
  have := isLocalization_addMonoidAlgebra (nonZeroDivisors D) (FractionRing D) Q
  have hdis : Disjoint ((nonZeroDivisors D).map (algebraMap D (AddMonoidAlgebra D Q)) :
      Set (AddMonoidAlgebra D Q)) (P : Set (AddMonoidAlgebra D Q)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨d, hd, rfl⟩
    exact hP d (nonZeroDivisors.ne_zero hd)
  rw [← IsLocalization.height_map_of_disjoint (S := AddMonoidAlgebra (FractionRing D) Q) _ P hdis]
  have : (P.map (algebraMap (AddMonoidAlgebra D Q) (AddMonoidAlgebra (FractionRing D) Q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ P ‹_› hdis
  have h := Ideal.height_le_ringKrullDim_of_ne_top this.ne_top
  rw [ringKrullDim_addMonoidAlgebra_of_field _ Q hQ] at h
  exact_mod_cast h

theorem ringKrullDim_addMonoidAlgebra_le (R : Type u) [CommRing R] [IsNoetherianRing R] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (hQ : Q.FG) : ringKrullDim (AddMonoidAlgebra R Q) ≤ ringKrullDim R + (spanFinrank Q : WithBot ℕ∞) := by
  have := isNoetherianRing_addMonoidAlgebra R Q hQ
  rw [ringKrullDim_le_iff_height_le]
  intro P hP
  set p := P.comap (algebraMap R (AddMonoidAlgebra R Q)) with hp
  have : P.LiesOver p := ⟨rfl⟩
  have h1 := Ideal.height_le_height_add_of_liesOver p P
  have h2 : (p.height : WithBot ℕ∞) ≤ ringKrullDim R := Ideal.height_le_ringKrullDim_of_isPrime
  have hle : p.map (algebraMap R (AddMonoidAlgebra R Q)) ≤ P := Ideal.map_comap_le
  have h3 : (P.map (Ideal.Quotient.mk (p.map (algebraMap R (AddMonoidAlgebra R Q))))).height ≤
      spanFinrank Q := by
    set P' := P.map (Ideal.Quotient.mk (p.map (algebraMap R (AddMonoidAlgebra R Q))))
    have hP' : P'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle)
    rw [← RingEquiv.height_map (quotientMapEquiv p) P']
    have : (P'.map (quotientMapEquiv p)).IsPrime := Ideal.map_isPrime_of_equiv _
    have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
    refine height_le_spanFinrank_of_comap_eq_bot Q hQ _ fun d hd hmem => hd ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [← Ideal.comap_symm, Ideal.mem_comap] at hmem
    have hm2 := quotientMapEquiv_symm_single_zero p (M := Q) a
    change (quotientMapEquiv p).symm (single 0 (Ideal.Quotient.mk p a)) ∈ P' at hmem
    rw [hm2, Ideal.mem_quotient_iff_mem hle] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
  calc (P.height : WithBot ℕ∞) ≤ ((p.height + (P.map (Ideal.Quotient.mk
        (p.map (algebraMap R (AddMonoidAlgebra R Q))))).height : ℕ∞) : WithBot ℕ∞) :=
        WithBot.coe_le_coe.2 h1
    _ = (p.height : WithBot ℕ∞) + ((P.map (Ideal.Quotient.mk
        (p.map (algebraMap R (AddMonoidAlgebra R Q))))).height : WithBot ℕ∞) := WithBot.coe_add ..
    _ ≤ ringKrullDim R + (spanFinrank Q : WithBot ℕ∞) := add_le_add h2 (by exact_mod_cast h3)

end MonoidAlgebraDimension
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
