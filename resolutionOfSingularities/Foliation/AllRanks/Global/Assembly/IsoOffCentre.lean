import Foliation.AllRanks.Global.Assembly.GaloisInvariantPieces
import Foliation.AllRanks.Global.Assembly.IntegralClosureSmoothOffDivisorProof
import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecIsoOffDivisor
import Foliation.AllRanks.Global.Assembly.IntegralClosureGaloisStability
import Foliation.Curves.GaloisCharts.CoarseSpaceDominationTransfer

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

namespace Foliation.AllRanks.Global.Assembly

open Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def integralClosureIncl (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E) (hKL : K ≤ L) :
    A →+* integralClosureInField K A L where
  toFun a := ⟨((a : K) : E), mem_integralClosureInField_of_mem hKL a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mem_of_mem_integralClosureInField_of_isChart (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E)
    (hch : IsAffineChart A) (x : K) (hx : ((x : K) : E) ∈ integralClosureInField K A L) : x ∈ A := by
  have hxi : IsIntegral (Statement.mapToExtension K A) ((x : K) : E) := by
    have h1 : ((x : K) : E) ∈ integralClosure (Statement.mapToExtension K A) E := hx.1
    exact (mem_integralClosure_iff _ _).1 h1
  apply hch.2.2 x
  obtain ⟨p, hpm, hp⟩ := hxi
  let eq := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
  let e : Statement.mapToExtension K A →+* A := eq.symm.toRingEquiv.toRingHom
  refine ⟨p.map e, hpm.map e, ?_⟩
  have hcomp : (algebraMap K E).comp ((algebraMap A K).comp e) = algebraMap (Statement.mapToExtension K A) E := by
    ext y
    exact congrArg Subtype.val (eq.apply_symm_apply y)
  apply (algebraMap K E).injective
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp, map_zero]
  exact hp

def integralClosureInterIncl (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E) (hKL : K ≤ L) :
    A →+* interSubfield K (integralClosureInField K A L) where
  toFun a := ⟨(a : K), mem_integralClosureInField_of_mem hKL a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem integralClosureInterIncl_bijective (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E) (hKL : K ≤ L)
    (hch : IsAffineChart A) : Function.Bijective (integralClosureInterIncl K A L hKL) :=
  ⟨fun a b h => Subtype.ext (congrArg (fun t : interSubfield K (integralClosureInField K A L) => (t : K)) h),
   fun y => ⟨⟨(y : K), mem_of_mem_integralClosureInField_of_isChart K A L hch y y.2⟩, rfl⟩⟩

theorem locSet_interSubfield_integralClosureInField_iff (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E) (hKL : K ≤ L)
    (hch : IsAffineChart A) (P' : Ideal (interSubfield K (integralClosureInField K A L))) (x : K) :
    x ∈ localizationSet k (interSubfield K (integralClosureInField K A L)) P' ↔ x ∈ localizationSet k A (P'.comap (integralClosureInterIncl K A L hKL)) := by
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    obtain ⟨a', rfl⟩ := (integralClosureInterIncl_bijective K A L hKL hch).2 a
    obtain ⟨b', rfl⟩ := (integralClosureInterIncl_bijective K A L hKL hch).2 b
    exact ⟨a', b', hb, rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨integralClosureInterIncl K A L hKL a, integralClosureInterIncl K A L hKL b, hb, rfl⟩

theorem interSubfield_localizationAt_integralClosureInField_eq [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (A : Subalgebra k K)
    (L : IntermediateField k E) (hKL : K ≤ L) (hch : IsAffineChart A) (hK : Algebra.IsAlgebraic K E)
    (hDst : IsAutomorphismStable K (integralClosureInField K A L)) [Fintype (chartGaloisGroup K (integralClosureInField K A L) hDst)]
    (Q : Ideal (integralClosureInField K A L)) (hQ : Q.IsPrime) :
    ((interSubfield K (Curves.GaloisCharts.localizationSubalgebra' (integralClosureInField K A L) Q hQ) : Subalgebra k K) : Set K) =
      localizationSet k A (Q.comap (integralClosureIncl K A L hKL)) := by
  ext x
  show ((x : K) : E) ∈ localizationSet k (integralClosureInField K A L) Q ↔ _
  rw [locSet_interSubfield_eq_of_stable K (integralClosureInField K A L) hDst hK Q hQ x, locSet_interSubfield_integralClosureInField_iff K A L hKL hch]
  rfl

theorem isLocalSubalgebra_interSubfield_of_isLocalRing (K : IntermediateField k E) (O : Subalgebra k E) [IsLocalRing O] :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (interSubfield K O) := by
  intro x hx
  have hxO : ((x : K) : E) ∈ O := hx
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨_, hxO⟩ : O) with h | h
  · left
    rw [Curves.GaloisCharts.subalgebra_isUnit_iff] at h
    refine ⟨hx, fun h0 => h.1 (by show ((x : K) : E) = 0; rw [h0]; rfl), ?_⟩
    show (((x⁻¹ : K)) : E) ∈ O
    rw [IntermediateField.coe_inv]
    exact h.2
  · right
    rw [Curves.GaloisCharts.subalgebra_isUnit_iff] at h
    have e : (((1 - x : K)) : E) = (((1 : O) - ⟨_, hxO⟩ : O) : E) := by simp
    refine ⟨(interSubfield K O).sub_mem (interSubfield K O).one_mem hx, fun h0 => h.1 (by rw [← e, h0]; rfl), ?_⟩
    show (((1 - x : K)⁻¹ : K) : E) ∈ O
    rw [IntermediateField.coe_inv, e]
    exact h.2

theorem integralClosureInField_smooth_near_prime [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) {sX s1 : ℕ} (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K) (hTop : CompleteSmoothModelHypotheses K F AX π) (A : Subalgebra k K) (f : K)
    (L : IntermediateField k E) (hKL : K ≤ L) (hTC : IsGoodKummerChart K F AX π A1 A f L)
    (hf : ((f : K) : E) ∈ integralClosureInField K A L) (Pr : Ideal (integralClosureInField K A L)) (hPr : Pr.IsPrime)
    (hfPr : (⟨_, hf⟩ : integralClosureInField K A L) ∉ Pr)
    (hX : Desingularization.LogRegularModels.localizationAt A (Pr.comap (integralClosureIncl K A L hKL)) ∈ spaceOfAffineCharts AX) :
    ∃ g : integralClosureInField K A L, g ∉ Pr ∧ Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (g : E)) := by
  haveI := perfectBaseField_of_charZero' k
  obtain ⟨hchA, _hspec, _hfA, _hf0, _hpull, _hKL', -, -, -, -, -, hEt, -⟩ := hTC
  have hTC' : Statement.mapToExtension K A ≤ integralClosureInField K A L := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
    exact mem_integralClosureInField_of_mem hKL ha
  let φA : A →+* integralClosureInField K A L := integralClosureIncl K A L hKL
  haveI hPA : (Pr.comap φA).IsPrime := Ideal.comap_isPrime φA Pr
  have hRA : Desingularization.LogRegularModels.localizationAt A (Pr.comap φA) ∈ spec A := ⟨_, hPA, rfl⟩
  obtain ⟨j, hj⟩ := (mem_spaceOfAffineCharts_iff AX (Desingularization.LogRegularModels.localizationAt A (Pr.comap φA))).1 hX
  have hcj : IsAffineChart (AX j) := isChart_of_isSmoothModel hTop.2.1.1 hTop.2.2.1 j
  obtain ⟨a₀, ha₀, b, hb, ha₀U, hbU, hab⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_away_eq_away_of_mem_spec k hchA hcj hRA hj
  have ha0 : a₀ ≠ 0 := ha₀U.2.1
  have hb0 : b ≠ 0 := hbU.2.1
  haveI := hTop.2.2.2.1 j

  have hsmK : Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k A a₀) := by
    rw [Curves.GaloisCharts.awaySubalgebra_eq_away, hab, ← Curves.GaloisCharts.awaySubalgebra_eq_away]
    exact Curves.GaloisCharts.smooth_awaySubalgebra_of_smooth hb hb0
  obtain ⟨a, ha_def⟩ : ∃ a : E, a = ((a₀ : K) : E) := ⟨_, rfl⟩
  have ha0E : a ≠ 0 := by
    rw [ha_def]
    intro h
    exact ha0 (Subtype.ext h)
  have haT : a ∈ Statement.mapToExtension K A := by rw [ha_def]; exact Subalgebra.mem_map.2 ⟨a₀, ha₀, rfl⟩
  have haC : a ∈ integralClosureInField K A L := hTC' haT
  have hsmE : Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) a) := by
    have e1 : Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) a = (Curves.GaloisCharts.awaySubalgebra k A a₀).map K.val := by
      rw [awaySubalgebra_map, ha_def]; rfl
    rw [e1]
    exact Algebra.Smooth.of_equiv (Subalgebra.equivMapOfInjective _ K.val Subtype.val_injective)

  haveI hP' : (Pr.comap (Subalgebra.inclusion hTC').toRingHom).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hgP, hle, hgEt⟩ := hEt _ hP' (fun x hx hmem => hfPr (by
    have e : (Subalgebra.inclusion hTC').toRingHom x = ⟨_, hf⟩ := Subtype.ext hx
    rw [← e]; exact hmem))
  have hg0 : ((g : Statement.mapToExtension K A) : E) ≠ 0 := fun h0 => hgP (by
    have : g = 0 := Subtype.ext h0
    rw [this]; exact Ideal.zero_mem _)
  obtain ⟨gC, hgCdef⟩ : ∃ gC : integralClosureInField K A L, (Subalgebra.inclusion hle).toRingHom g = gC := ⟨_, rfl⟩
  have hxy : ((g : Statement.mapToExtension K A) : E) = (gC : E) := by rw [← hgCdef]; rfl
  have hgC0 : (gC : E) ≠ 0 := hxy ▸ hg0
  have haTg : a ∈ Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E) := Curves.GaloisCharts.le_awaySubalgebra k _ _ haT
  have haCg : a ∈ Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E) := Curves.GaloisCharts.le_awaySubalgebra k _ _ haC

  have h1e := etale_awaySubalgebra_incl' hle g gC hgCdef hxy hg0 hgEt
  have h2e := etale_le_awaySubalgebra (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) haCg ha0E
  have h3e := etale_le_awaySubalgebra (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) haTg ha0E
  have hle4 := awaySubalgebra_mono (awaySubalgebra_mono' hle hxy) a
  letI : Algebra (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a) :=
    (Subalgebra.inclusion (Curves.GaloisCharts.le_awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)).toRingHom.toAlgebra
  letI : Algebra (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    (Subalgebra.inclusion hle4).toRingHom.toAlgebra
  letI : Algebra (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    ((Subalgebra.inclusion hle4).toRingHom.comp
      (Subalgebra.inclusion (Curves.GaloisCharts.le_awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)).toRingHom).toAlgebra
  haveI : IsScalarTower (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E))
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E))
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a) := RingHom.etale_algebraMap.1 h3e
  haveI : Algebra.Etale (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E))
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) := by
    apply RingHom.etale_algebraMap.1
    have e : algebraMap (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E))
        (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) =
        (Subalgebra.inclusion (Curves.GaloisCharts.le_awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a)).toRingHom.comp
          (Subalgebra.inclusion (awaySubalgebra_mono' hle hxy)).toRingHom := by
      ext; rfl
    rw [e]
    exact RingHom.Etale.stableUnderComposition _ _ h1e h2e
  haveI : Algebra.Etale (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    Algebra.Etale.of_restrictScalars (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) _ _
  haveI : Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a) := by
    rw [← awaySubalgebra_mul _ haT g.2 ha0E hg0, mul_comm, awaySubalgebra_mul _ g.2 haT hg0 ha0E]
    exact Curves.GaloisCharts.smooth_awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) a) hsmE
      ⟨((g : Statement.mapToExtension K A) : E), Curves.GaloisCharts.le_awaySubalgebra k _ a g.2⟩ hg0
  haveI : IsScalarTower k (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsmC : Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    Algebra.Smooth.comp k (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a) _

  have ha₀P : φA ⟨a₀, ha₀⟩ ∉ Pr := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hPA ⟨a₀, ha₀⟩).1 ha₀U
  have hgCP : gC ∉ Pr := by rw [← hgCdef]; exact hgP
  refine ⟨φA ⟨a₀, ha₀⟩ * gC, fun hm => (hPr.mem_or_mem hm).elim ha₀P hgCP, ?_⟩
  have ecoe : ((φA ⟨a₀, ha₀⟩ * gC : integralClosureInField K A L) : E) = a * (gC : E) := by
    rw [ha_def]; rfl
  rw [ecoe, awaySubalgebra_mul _ haC gC.2 ha0E hgC0]
  exact hsmC

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem interSubfield_member_eq_localRing_offCentre : KummerQuotientModelIsoOffZ.{u} := by
  intro R hR P hP k E _ _ _ _ _ _ K hK F sX s1 AX π A1 hTop hIso A f L hTC hD hf
  classical
  have hTC0 := hTC
  obtain ⟨hchA, hspec, hfA, hf0, hpull, hKL, hKum, -, -, -, -, -, -⟩ := hTC0
  have hf0' : (⟨_, hf⟩ : integralClosureInField K A L) ≠ 0 := fun h =>
    hf0 (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K A L) hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0' hP
  have hDst : IsAutomorphismStable K (integralClosureInField K A L) := integralClosureGaloisStable k E K hK F sX s1 AX π A1 A f L hTC
  haveI : Finite (chartGaloisGroup K (integralClosureInField K A L) hDst) := finite_chartGaloisGroup K L hKum (integralClosureInField K A L) inf_le_right hDst
  letI : Fintype (chartGaloisGroup K (integralClosureInField K A L) hDst) := Fintype.ofFinite _
  have hXo : IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := isOpenIn_spaceOfAffineCharts_of_smooth hTop.2.1 hTop.2.2.1
  constructor

  · intro OX hOX h1 hOXA
    obtain ⟨p0, hp0, hOXe⟩ := hOXA
    subst hOXe
    have hRAloc := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp0
    have hfRA : (f : K) ∈ Desingularization.LogRegularModels.localizationAt A p0 := le_localizationAt A p0 hfA
    have hfU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A p0) f := by
      by_contra hnu
      have h1p : (1 : K) ∈ pullback (spaceOfAffineCharts AX) π (Desingularization.LogRegularModels.localizationAt A p0) :=
        Submodule.subset_span ⟨_, hOX, ⟨le_rfl, subset_rfl⟩, h1⟩
      rw [hpull _ ⟨p0, hp0, rfl⟩] at h1p
      have hfN : (f : K) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p0) := ⟨hfRA, hnu⟩
      have h1N : (1 : K) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p0) := by
        rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hRAloc]
        exact (Submodule.span_mono (Set.singleton_subset_iff.2 hfN)) h1p
      exact h1N.2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one _)
    have hfp : (⟨f, hfA⟩ : A) ∉ p0 := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp0 ⟨f, hfA⟩).1 hfU

    let ιe := RingEquiv.ofBijective (integralClosureInterIncl K A L hKL) (integralClosureInterIncl_bijective K A L hKL hchA)
    letI : Algebra (interSubfield K (integralClosureInField K A L)) (integralClosureInField K A L) := (intersectionInclusion K (integralClosureInField K A L)).toAlgebra
    letI := chartGaloisGroupAction K (integralClosureInField K A L) hDst
    have hfixD : ∀ b : integralClosureInField K A L, (∀ g : chartGaloisGroup K (integralClosureInField K A L) hDst, g • b = b) → (b : E) ∈ K := by
      intro b hb
      refine mem_of_forall_algEquiv_fixed K hK (b : E) (fun σ => ?_)
      have h := hb (Foliation.AllRanks.Global.Assembly.chartGaloisGroup.ofAlgEquiv K (integralClosureInField K A L) hDst σ)
      exact congrArg Subtype.val h
    haveI : Algebra.IsInvariant (interSubfield K (integralClosureInField K A L)) (integralClosureInField K A L) (chartGaloisGroup K (integralClosureInField K A L) hDst) :=
      ⟨fun b hb => ⟨⟨⟨_, hfixD b hb⟩, b.2⟩, Subtype.ext rfl⟩⟩
    haveI : Algebra.IsIntegral (interSubfield K (integralClosureInField K A L)) (integralClosureInField K A L) :=
      Algebra.IsInvariant.isIntegral (interSubfield K (integralClosureInField K A L)) (integralClosureInField K A L) (chartGaloisGroup K (integralClosureInField K A L) hDst)
    let P' : Ideal (interSubfield K (integralClosureInField K A L)) := p0.comap ιe.symm.toRingHom
    haveI hP' : P'.IsPrime := Ideal.comap_isPrime _ _
    have hker : (⊥ : Ideal (integralClosureInField K A L)).comap (algebraMap (interSubfield K (integralClosureInField K A L)) (integralClosureInField K A L)) ≤ P' := by
      intro c hc
      have h0 : algebraMap (interSubfield K (integralClosureInField K A L)) (integralClosureInField K A L) c = 0 := hc
      have h0' : ((algebraMap (interSubfield K (integralClosureInField K A L)) (integralClosureInField K A L) c : integralClosureInField K A L) : E) =
          ((0 : integralClosureInField K A L) : E) := congrArg (fun t : integralClosureInField K A L => (t : E)) h0
      have : c = 0 := Subtype.ext (Subtype.ext h0')
      rw [this]; exact P'.zero_mem
    obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P' ⊥ hker
    have hQA : Q.comap (integralClosureIncl K A L hKL) = p0 := by
      ext a
      show integralClosureIncl K A L hKL a ∈ Q ↔ a ∈ p0
      have e1 : integralClosureIncl K A L hKL a = algebraMap (interSubfield K (integralClosureInField K A L)) (integralClosureInField K A L) (ιe a) := rfl
      rw [e1, ← Ideal.mem_comap]
      change ιe a ∈ Q.under (interSubfield K (integralClosureInField K A L)) ↔ _
      rw [hQP]
      show ιe.symm (ιe a) ∈ p0 ↔ a ∈ p0
      rw [RingEquiv.symm_apply_apply]
    have hfQ : (⟨_, hf⟩ : integralClosureInField K A L) ∉ Q := by
      intro h
      apply hfp
      rw [← hQA]
      exact h
    have hsm := integralClosureInField_smooth_near_prime K F AX π A1 hTop A f L hKL hTC hf Q hQ hfQ (by rw [hQA]; exact hOX)
    obtain ⟨hmem0, -⟩ := locSet_mem_principalizedResolutionLocalRings_of_smooth_off_divisor R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0' hP Q hQ hfQ hsm
      (Curves.GaloisCharts.localizationSubalgebra' (integralClosureInField K A L) Q hQ) rfl
    refine ⟨_, hmem0, ?_⟩
    apply SetLike.coe_injective
    rw [interSubfield_localizationAt_integralClosureInField_eq K A L hKL hchA hK hDst Q hQ, hQA, localizationSet_eq_localizationAt hp0]

  · intro O hO OX hOX h1 hdom
    haveI : IsLocalRing O := (isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0' hP O hO).toIsLocalRing
    have hDO : integralClosureInField K A L ≤ O := base_le_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0' hP O hO
    have hSloc := isLocalSubalgebra_interSubfield_of_isLocalRing K O
    have hAS : A ≤ interSubfield K O := fun a ha => hDO (mem_integralClosureInField_of_mem hKL ha)
    obtain ⟨RA, ⟨hRA, hSRA⟩, huniq⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hSloc hAS
    have hpullRA := hpull RA hRA
    obtain ⟨R₂, hR₂X, hRAR₂⟩ : ∃ R₂ ∈ spaceOfAffineCharts AX, Dominates RA R₂ := by
      by_contra hno
      push_neg at hno
      have hset : {g | ∃ R' ∈ spaceOfAffineCharts AX, Dominates RA R' ∧ g ∈ π R'} = (∅ : Set K) := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨R', hR', hd', -⟩
        exact hno R' hR' hd'
      have hfs : (f : K) ∈ spanIn RA {(f : K)} := Submodule.subset_span rfl
      rw [← hpullRA] at hfs
      have hfs' : (f : K) ∈ spanIn RA {g | ∃ R' ∈ spaceOfAffineCharts AX, Dominates RA R' ∧ g ∈ π R'} := hfs
      rw [hset, spanIn, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at hfs'
      exact hf0 hfs'
    obtain ⟨V, hV, hVS⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hSloc
    have hXv : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hTop.2.1 hTop.2.2.1
    have hSOX : Dominates (interSubfield K O) OX := ringDominates_iff_dominates.1 hdom
    have hR₂OX : R₂ = OX := hXv.2 R₂ hR₂X OX hOX V hV
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hVS (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hSRA hRAR₂))
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hVS hSOX)
    subst hR₂OX
    have hRAeq : RA = R₂ := hIso.2 RA R₂ (hspec hRA) hR₂X h1 (ringDominates_iff_dominates.2 hRAR₂)
    subst hRAeq
    obtain ⟨p0, hp0, hRAe⟩ := hRA
    subst hRAe
    have hRAloc := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp0
    have hfRA : (f : K) ∈ Desingularization.LogRegularModels.localizationAt A p0 := le_localizationAt A p0 hfA
    have hfU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A p0) f := by
      by_contra hnu
      have h1p : (1 : K) ∈ pullback (spaceOfAffineCharts AX) π (Desingularization.LogRegularModels.localizationAt A p0) :=
        Submodule.subset_span ⟨_, hR₂X, hRAR₂, h1⟩
      rw [hpullRA] at h1p
      have hfN : (f : K) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p0) := ⟨hfRA, hnu⟩
      have h1N : (1 : K) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p0) := by
        rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hRAloc]
        exact (Submodule.span_mono (Set.singleton_subset_iff.2 hfN)) h1p
      exact h1N.2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one _)
    let incl : integralClosureInField K A L →+* O := (Subalgebra.inclusion hDO).toRingHom
    let Pr : Ideal (integralClosureInField K A L) := (IsLocalRing.maximalIdeal O).comap incl
    haveI hPr : Pr.IsPrime := Ideal.comap_isPrime incl _
    have hcD : ∀ b : integralClosureInField K A L, b ∈ Pr ↔ IsNonunitIn (O : Set E) (b : E) := by
      intro b
      show incl b ∈ IsLocalRing.maximalIdeal O ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Curves.GaloisCharts.subalgebra_isUnit_iff]
      show ¬ (((b : E)) ≠ 0 ∧ ((b : E))⁻¹ ∈ O) ↔ _
      simp only [IsNonunitIn, ne_eq, SetLike.mem_coe, not_and]
      tauto
    have hfPr : (⟨_, hf⟩ : integralClosureInField K A L) ∉ Pr := by
      rw [hcD]
      simp only [IsNonunitIn, SetLike.mem_coe, not_or]
      refine ⟨fun h => hf0 (Subtype.ext h), ?_⟩
      have hinv : (f : K)⁻¹ ∈ interSubfield K O := hSRA.1 hfU.2.2
      have hinv' : ((((f : K)⁻¹ : K)) : E) ∈ O := hinv
      rw [IntermediateField.coe_inv] at hinv'
      exact not_not.2 hinv'
    haveI hPA : (Pr.comap (integralClosureIncl K A L hKL)).IsPrime := Ideal.comap_isPrime _ _
    have hc : ∀ a : A, a ∈ Pr.comap (integralClosureIncl K A L hKL) ↔ IsNonunitIn (interSubfield K O : Set K) (a : K) := by
      intro a
      rw [Ideal.mem_comap, hcD]
      show IsNonunitIn (O : Set E) ((a : K) : E) ↔ _
      simp only [IsNonunitIn, SetLike.mem_coe]
      have h2 : (((a : K) : E))⁻¹ ∈ O ↔ (a : K)⁻¹ ∈ interSubfield K O := by
        show _ ↔ (((a : K)⁻¹ : K) : E) ∈ O
        rw [IntermediateField.coe_inv]
      have h3 : ((a : K) : E) = 0 ↔ (a : K) = 0 := by
        constructor
        · intro h; exact Subtype.ext h
        · intro h; rw [h]; rfl
      rw [h2, h3]
    have hdomP : Dominates (interSubfield K O) (Desingularization.LogRegularModels.localizationAt A (Pr.comap (integralClosureIncl K A L hKL))) := by
      rw [← ringDominates_iff_dominates, ← localizationSet_eq_localizationAt hPA]
      exact Curves.GaloisCharts.ringDominates_localizationSet_of_nonunits_eq A _ (interSubfield K O) (fun a => hAS a.2) hc
    have hcen : Desingularization.LogRegularModels.localizationAt A (Pr.comap (integralClosureIncl K A L hKL)) = Desingularization.LogRegularModels.localizationAt A p0 :=
      huniq _ ⟨⟨_, hPA, rfl⟩, hdomP⟩
    have hsm := integralClosureInField_smooth_near_prime K F AX π A1 hTop A f L hKL hTC hf Pr hPr hfPr (by rw [hcen]; exact hR₂X)
    obtain ⟨-, huniq0⟩ := locSet_mem_principalizedResolutionLocalRings_of_smooth_off_divisor R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0' hP Pr hPr hfPr hsm
      (Curves.GaloisCharts.localizationSubalgebra' (integralClosureInField K A L) Pr hPr) rfl
    have hOeq : O = Curves.GaloisCharts.localizationSubalgebra' (integralClosureInField K A L) Pr hPr := huniq0 O hO (by
      rw [Curves.GaloisCharts.coe_localizationSubalgebra']
      exact Curves.GaloisCharts.ringDominates_localizationSet_of_nonunits_eq (integralClosureInField K A L) Pr O (fun b => hDO b.2) hcD)
    rw [hOeq]
    apply SetLike.coe_injective
    rw [interSubfield_localizationAt_integralClosureInField_eq K A L hKL hchA hK hDst Pr hPr, localizationSet_eq_localizationAt hPA, hcen]

end Foliation.AllRanks.Global.Assembly
