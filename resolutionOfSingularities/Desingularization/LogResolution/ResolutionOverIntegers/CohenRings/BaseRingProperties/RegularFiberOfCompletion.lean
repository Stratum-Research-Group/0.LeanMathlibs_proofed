import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.QuasiExcellentFiniteTypeCompleteDVR
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.QuotientFormalFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.GeometricallyRegularCharZeroFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.JacobianFormalFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.JacobianCriterionCharZeroPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FiberLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.OpenRegularLocusGeneric
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.NagataCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularLocusOpenness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SeparablePolynomialExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.CoefficientDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.GeometricRegularity

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.FormalFiber

variable {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

def intDerivationOfDerivation {R : Type u} [CommRing R] (D : Derivation ℤ R R) : IntDerivation R :=
  ⟨D.toLinearMap.toAddMonoidHom, fun a b => by
    change D (a * b) = a * D b + b * D a
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩

theorem exists_generators_localization_linearIndependent_mod_sq {R : Type u} [CommRing R] [IsNoetherianRing R] (J : Ideal R) [J.IsPrime] :
    ∃ (h : ℕ) (y : Fin h → R), (∀ j, y j ∈ J) ∧
      (Ideal.span (Set.range y)).map (algebraMap _ (Localization.AtPrime J)) =
        J.map (algebraMap _ (Localization.AtPrime J)) ∧
      ∀ (l : Fin h → R) (g : R), g ∉ J → g * ∑ k, l k * y k ∈ J ^ 2 → ∀ k, l k ∈ J := by
  classical
  have hmem : ∀ x ∈ J, algebraMap R (Localization.AtPrime J) x ∈
      maximalIdeal (Localization.AtPrime J) := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime J) J x).mpr hx
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian J : J.FG)
  have hGJ : ∀ g ∈ G, g ∈ J := fun g hg => hG ▸ Ideal.subset_span hg
  let v : G → CotangentSpace (Localization.AtPrime J) := fun g =>
    (maximalIdeal _).toCotangent ⟨algebraMap _ _ (g : R), hmem _ (hGJ _ g.2)⟩
  have hv : Submodule.span (ResidueField (Localization.AtPrime J)) (Set.range v) = ⊤ := by
    refine (GeometricallyRegularFibers.JacobianAtPoint.span_toCotangent_eq_top_iff_span_eq_maximalIdeal _ (fun g : G => algebraMap _ (Localization.AtPrime J)
      (g : R)) (fun g => hmem _ (hGJ _ g.2))).mpr ?_
    have h1 : Ideal.map (algebraMap R (Localization.AtPrime J))
        (Ideal.span (G : Set R)) = Ideal.span (Set.range fun g : G =>
          algebraMap _ (Localization.AtPrime J) (g : R)) := by
      rw [Ideal.map_span]; congr 1; ext z; simp
    rw [← h1, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact congrArg _ hG
  obtain ⟨ι, a, ha, hsp, hli⟩ := exists_linearIndependent' (ResidueField (Localization.AtPrime J)) v
  have : Finite ι := Finite.of_injective a ha
  let eq : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let y : Fin (Nat.card ι) → R := fun j => ((a (eq j) : G) : R)
  have hyJ : ∀ j, y j ∈ J := fun j => hGJ _ (a (eq j)).2
  have hyspan : Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime J) (y j)) =
      maximalIdeal _ := by
    refine (GeometricallyRegularFibers.JacobianAtPoint.span_toCotangent_eq_top_iff_span_eq_maximalIdeal _ _ (fun j => hmem _ (hyJ j))).mp ?_
    have hr : (Set.range fun j => (maximalIdeal (Localization.AtPrime J)).toCotangent
        ⟨algebraMap _ _ (y j), hmem _ (hyJ j)⟩) = Set.range (v ∘ a) := by
      ext z; simp only [Set.mem_range, Function.comp]; constructor
      · rintro ⟨j, rfl⟩; exact ⟨eq j, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨eq.symm t, by simp [y, v]⟩
    rw [hr, hsp, hv]
  refine ⟨_, y, hyJ, ?_, ?_⟩
  · rw [Localization.AtPrime.map_eq_maximalIdeal, ← hyspan, Ideal.map_span, ← Set.range_comp]; rfl
  · intro l g hg hm k
    have hli' : LinearIndependent (ResidueField (Localization.AtPrime J)) (fun j => v (a (eq j))) :=
      hli.comp eq eq.injective
    have hu : IsUnit (algebraMap _ (Localization.AtPrime J) g) :=
      IsLocalization.map_units (Localization.AtPrime J) (⟨g, hg⟩ : J.primeCompl)
    have h2 : algebraMap _ (Localization.AtPrime J) (∑ k, l k * y k) ∈ maximalIdeal (Localization.AtPrime J) ^ 2 := by
      have := Ideal.mem_map_of_mem (algebraMap _ (Localization.AtPrime J)) hm
      rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal, map_mul] at this
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 this
    have h3 : ∑ j, residue (Localization.AtPrime J) (algebraMap _ _ (l j)) • v (a (eq j)) = 0 := by
      have : ∑ j, residue (Localization.AtPrime J) (algebraMap _ _ (l j)) • v (a (eq j)) =
          (maximalIdeal (Localization.AtPrime J)).toCotangent
            (∑ j, algebraMap _ (Localization.AtPrime J) (l j) • ⟨algebraMap _ _ (y j), hmem _ (hyJ j)⟩) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        rfl
      rw [this, Ideal.toCotangent_eq_zero]
      rw [map_sum] at h2
      rw [AddSubmonoidClass.coe_finsetSum]
      refine (congrArg (· ∈ _) (Finset.sum_congr rfl fun j _ => ?_)).mp h2
      rw [map_mul]; rfl
    have h4 := Fintype.linearIndependent_iff.1 hli' _ h3 k
    rw [residue_eq_zero_iff] at h4
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime J) J _).1 h4

theorem exists_jacobianDet_not_mem_of_not_mem (hB : FrobeniusLiftBase Λ p κ red s t φ) (n : ℕ) (J : Ideal (MvPolynomial (Fin n) Λ)) [J.IsPrime]
    (hp : (p : MvPolynomial (Fin n) Λ) ∉ J) :
    ∃ (h : ℕ) (y : Fin h → MvPolynomial (Fin n) Λ) (d : Fin h → IntDerivation (MvPolynomial (Fin n) Λ)), (∀ j, y j ∈ J) ∧
      (Ideal.span (Set.range y)).map (algebraMap _ (Localization.AtPrime J)) =
        J.map (algebraMap _ (Localization.AtPrime J)) ∧ jacobianDet d y ∉ J := by
  have := hB.noeth
  obtain ⟨h, y, hy, hsp, hind⟩ := exists_generators_localization_linearIndependent_mod_sq J
  choose D hD using fun i => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUnique_derivation_of_isPBasisPair p Fact.out (Fin.append s t)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasisPair_append_of_frobeniusLiftBase hB) i).exists
  have hD' : PolydiscFrobeniusLift.IsDualToCoordinates s t D := fun i j => by
    rw [hD i j]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  obtain ⟨sel, hsel⟩ := PolydiscFrobeniusLift.existsJacobianMinorNotMemOfPNotMem_of_regularLocusOpenOfBase p (FlatnessAndRegularity.regularLocusOpenOfBase p) Λ κ red e m s t φ hB D hD' n h J inferInstance hp y hy hind
  refine ⟨h, y, fun k => intDerivationOfDerivation (PolydiscFrobeniusLift.derivativeRowDerivation (fun i : Fin m => D (Fin.natAdd e i)) (sel k)), hy, hsp, ?_⟩
  intro hm
  apply hsel
  have : jacobianDet (fun k => intDerivationOfDerivation (PolydiscFrobeniusLift.derivativeRowDerivation (fun i : Fin m => D (Fin.natAdd e i)) (sel k))) y =
      PolydiscFrobeniusLift.jacobianMinor (fun i : Fin m => D (Fin.natAdd e i)) y sel := by
    unfold jacobianDet PolydiscFrobeniusLift.jacobianMinor
    rw [← Matrix.det_transpose]
    congr 1
    refine Matrix.ext fun a b => ?_
    exact (PolydiscFrobeniusLift.derivativeRowDerivation_apply (fun i : Fin m => D (Fin.natAdd e i)) (sel a) (y b))
  rwa [this] at hm

theorem isRegularFiber_localCompletion_of_not_mem (hB : FrobeniusLiftBase Λ p κ red s t φ) (n : ℕ) (P : Ideal (MvPolynomial (Fin n) Λ)) [P.IsPrime]
    (J : Ideal (Localization.AtPrime P)) [J.IsPrime] (hpJ : (p : Localization.AtPrime P) ∉ J) :
    IsRegularFiber (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) J := by
  have := hB.noeth
  have : IsRegularLocalRing Λ := PolydiscFrobeniusLift.CotangentIndependence.isRegularLocalRing_of_frobeniusLiftBase hB
  have : IsRegularRing Λ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing Λ
  have : IsRegularLocalRing (Localization.AtPrime P) := IsRegularRing.isRegularLocalRing_localization P
  have : IsRegularLocalRing (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) := GeometricallyRegularFibers.DerivationExtension.isRegularLocalRing_localCompletion _
  apply GeometricallyRegularFibers.regularFiberOfRegularLocalizationQuotients
  intro Q' _ hQ'
  have : IsRegularLocalRing (Localization.AtPrime Q') := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationAtPrimeIsRegular _ Q'
  set J₀ : Ideal (MvPolynomial (Fin n) Λ) := J.comap (algebraMap _ (Localization.AtPrime P)) with hJ₀
  have hpJ₀ : (p : MvPolynomial (Fin n) Λ) ∉ J₀ := fun h => hpJ (by simpa [hJ₀, Ideal.mem_comap] using h)
  obtain ⟨h, y, d, hy, hspan, hdet⟩ := exists_jacobianDet_not_mem_of_not_mem hB n J₀ hpJ₀
  let ι : MvPolynomial (Fin n) Λ →+* CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P) :=
    (algebraMap (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).comp (algebraMap _ _)
  have hι : Q'.comap ι = J₀ := by
    rw [hJ₀, ← hQ', Ideal.comap_comap]
  have hDA : ∀ k : Fin h, ∃ d' : IntDerivation (Localization.AtPrime P), ∀ r,
      d'.1 (algebraMap _ (Localization.AtPrime P) r) = algebraMap _ (Localization.AtPrime P) ((d k).1 r) := fun k =>
    GeometricallyRegularFibers.DerivationExtension.exists_intDerivation_localization_extends P.primeCompl (Localization.AtPrime P) (d k)
  choose dA hdA using hDA
  choose dC hdC using fun k => GeometricallyRegularFibers.DerivationExtension.exists_intDerivation_localCompletion_extends (dA k)
  have hdι : ∀ k r, (dC k).1 (ι r) = ι ((d k).1 r) := by
    intro k r
    simp only [ι, RingHom.comp_apply]
    rw [hdC, hdA]
  have hFQ : ∀ j, ι (y j) ∈ Q' := fun j => by
    have : y j ∈ Q'.comap ι := by rw [hι]; exact hy j
    exact this
  have hjac : jacobianDet dC (fun j => ι (y j)) = ι (jacobianDet d y) := by
    unfold jacobianDet
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [hdι]
  have hj : jacobianDet dC (fun j => ι (y j)) ∉ Q' := by
    rw [hjac]
    intro hm
    apply hdet
    have : jacobianDet d y ∈ Q'.comap ι := hm
    rwa [hι] at this
  let f : Fin h → maximalIdeal (Localization.AtPrime Q') := fun j =>
    ⟨algebraMap _ _ (ι (y j)), (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q' _).2 (hFQ j)⟩
  have hl := JacobianCriterion.linearIndependent_toCotangent_of_jacobianDet_not_mem Q' (fun j => ι (y j)) dC hFQ hj f (fun j => rfl)
  have hreg := JacobianCriterion.isRegularLocalRing_quotient_span_of_linearIndependent f hl
  let ρ : MvPolynomial (Fin n) Λ →+* Localization.AtPrime Q' := (algebraMap _ (Localization.AtPrime Q')).comp ι
  have hI : J.map ((algebraMap (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (Localization.AtPrime Q')).comp
      (algebraMap (Localization.AtPrime P) _)) = Ideal.span (Set.range fun j => (f j : Localization.AtPrime Q')) := by
    have hJm : J = J₀.map (algebraMap _ (Localization.AtPrime P)) :=
      (IsLocalization.map_under P.primeCompl _ J).symm
    rw [hJm, Ideal.map_map]
    change J₀.map ρ = _
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      have hg' : algebraMap _ (Localization.AtPrime J₀) g ∈
          (Ideal.span (Set.range y)).map (algebraMap _ (Localization.AtPrime J₀)) := by
        rw [hspan]; exact Ideal.mem_map_of_mem _ hg
      obtain ⟨t, ht, htg⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff J₀.primeCompl _ _ _).1 hg'
      have htQ : ι t ∈ Q'.primeCompl := show ι t ∉ Q' from fun hm => ht (show t ∈ J₀ by
        rw [← hι]; exact hm)
      have hu : IsUnit (ρ t) :=
        IsLocalization.map_units (Localization.AtPrime Q') (⟨ι t, htQ⟩ : Q'.primeCompl)
      have h2 : ρ (t * g) ∈ Ideal.span (Set.range fun j => (f j : Localization.AtPrime Q')) := by
        have := Ideal.mem_map_of_mem ρ htg
        rw [Ideal.map_span, ← Set.range_comp] at this
        exact this
      rw [map_mul] at h2
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h2
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_map_of_mem ρ (hy j)
  rw [hI]
  exact hreg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.GeometricRegularity
