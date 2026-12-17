import Foliation.Curves.GaloisCharts.GoodDerivationFlatEtale
import Foliation.Curves.GaloisCharts.SaturationRestrictedDerivation
import Foliation.Curves.GaloisCharts.CoarseSpaceGaloisInvariants
import Foliation.Statement.ProjectiveLineModel

open Foliation.Statement.CompleteModels IsLocalRing

universe u

namespace Foliation.Curves.GaloisCharts

theorem isLocalization_unitsComap_of_surj {Rx T : Type*} [CommRing Rx] [CommRing T] [Algebra Rx T]
    (hinj : Function.Injective (algebraMap Rx T))
    (hsurj : ∀ t : T, ∃ a b : Rx, IsUnit (algebraMap Rx T b) ∧ t * algebraMap Rx T b = algebraMap Rx T a) :
    IsLocalization ((IsUnit.submonoid T).comap (algebraMap Rx T)) T := by
  refine ⟨fun y => (IsUnit.mem_submonoid_iff _).mp y.2, fun t => ?_, fun {x y} h => ⟨1, by rw [hinj h]⟩⟩
  obtain ⟨a, b, hb, h⟩ := hsurj t
  exact ⟨(a, ⟨b, (IsUnit.mem_submonoid_iff _).mpr hb⟩), h⟩

theorem away_lift_injective {Rx Af T : Type*} [CommRing Rx] [IsDomain Rx] [CommRing Af] [Algebra Rx Af]
    [CommRing T] (f : Rx) (hf : f ≠ 0) [IsLocalization.Away f Af] (g : Rx →+* T) (hg : Function.Injective g)
    (hu : IsUnit (g f)) : Function.Injective (IsLocalization.Away.lift f hu : Af →+* T) := by
  have hinj : Function.Injective (algebraMap Rx Af) :=
    IsLocalization.injective Af (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  unfold IsLocalization.Away.lift
  exact (IsLocalization.lift_injective_iff _).2 fun x y =>
    ⟨fun h => by rw [hinj h], fun h => by rw [hg h]⟩

theorem good_maximalIdeal_iff_isGood {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [IsLocalRing R]
    (V : Derivation k R R) : GlobalStep.NotInvariantOrNonnilpotentOnCotangent (maximalIdeal R) V ↔ Statement.RankOne.IsLogCanonical k V := Iff.rfl

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem isLogCanonicalAt_transfer_of_etale_away (A : Subalgebra k K) (P : Ideal A) [hP : P.IsPrime] (OX : Subalgebra k K)
    (hOX : (OX : Set K) = localizationSet k A P)
    (Q : Ideal (integralClosureIn k A L)) [hQ : Q.IsPrime] (O : Subalgebra k L)
    (hO : (O : Set L) = localizationSet k (integralClosureIn k A L) Q) (hres : comapBaseField k K O = OX)
    (f : A) (hfP : f ∉ P) (Af Bf : Type u) [CommRing Af] [CommRing Bf] [Algebra A Af] [IsLocalization.Away f Af]
    [Algebra (integralClosure A L) Bf] [IsLocalization.Away (algebraMap A (integralClosure A L) f) Bf]
    [Algebra Af Bf] (het : Algebra.Etale Af Bf)
    (hcAB : ∀ a : A, algebraMap Af Bf (algebraMap A Af a) =
      algebraMap (integralClosure A L) Bf (algebraMap A (integralClosure A L) a))
    (θ : Derivation k K K) (hθ : ∀ a ∈ OX, θ a ∈ OX) (hgood : IsLogCanonicalAt k OX θ)
    (V : Derivation k L L) (hV : ∀ a : K, V (algebraMap K L a) = algebraMap K L (θ a)) :
    (∀ a ∈ O, V a ∈ O) ∧ IsLogCanonicalAt k O V := by
  classical
  have hAOX : A ≤ OX := fun a ha => by
    rw [← SetLike.mem_coe, hOX]
    exact ⟨⟨a, ha⟩, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  have hDO : integralClosureIn k A L ≤ O := fun a ha => by
    rw [← SetLike.mem_coe, hO]
    exact ⟨⟨a, ha⟩, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  have hle : ∀ s ∈ OX, algebraMap K L s ∈ O := fun s hs => by
    rw [← hres] at hs; exact mem_comapBaseField'.mp hs
  letI : Algebra A OX := (Subalgebra.inclusion hAOX).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime OX P := Statement.isLocalization_of_localizationSet A P OX hOX hAOX
  haveI : IsLocalRing OX := IsLocalization.AtPrime.isLocalRing OX P
  letI : Algebra (integralClosureIn k A L) O := (Subalgebra.inclusion hDO).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime O Q :=
    Statement.isLocalization_of_localizationSet (integralClosureIn k A L) Q O hO hDO
  haveI : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O Q
  let φ : OX →+* O :=
    { toFun := fun s => ⟨algebraMap K L s, hle s s.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  letI : Algebra OX O := φ.toAlgebra
  have hφ : ∀ s : OX, ((algebraMap OX O s : O) : L) = algebraMap K L s := fun _ => rfl
  haveI : IsLocalHom (algebraMap OX O) := ⟨fun s hs => by
    rw [isUnit_iff_coe_inv_mem] at hs ⊢
    rw [hφ] at hs
    obtain ⟨h0, h1⟩ := hs
    refine ⟨fun h => h0 (by rw [h, map_zero]), ?_⟩
    have h2 : (s : K)⁻¹ ∈ comapBaseField k K O := mem_comapBaseField'.mpr (by rwa [map_inv₀])
    rwa [hres] at h2⟩

  have hfA : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  haveI := het
  have hfS : IsUnit (algebraMap A OX f) := IsLocalization.map_units OX (⟨f, hfP⟩ : P.primeCompl)
  letI : Algebra (Af) OX := (IsLocalization.Away.lift f hfS).toAlgebra
  letI : Algebra (Af) O :=
    ((algebraMap OX O).comp (algebraMap (Af) OX)).toAlgebra
  haveI : IsScalarTower (Af) OX O := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let jB : integralClosure A L →+* O :=
    { toFun := fun b => ⟨(b : L), hDO (show (b : L) ∈ integralClosureIn k A L from b.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hjB : ∀ a : A, jB (algebraMap A (integralClosure A L) a) = algebraMap OX O (algebraMap A OX a) := fun a => Subtype.ext rfl
  have hfR : IsUnit (jB (algebraMap A (integralClosure A L) f)) := by rw [hjB]; exact hfS.map _
  letI : Algebra (Bf) O :=
    (IsLocalization.Away.lift (algebraMap A (integralClosure A L) f) hfR).toAlgebra
  haveI : IsScalarTower (Af) (Bf) O := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    refine RingHom.ext fun a => ?_
    change φ (IsLocalization.Away.lift f hfS (algebraMap A _ a)) =
      IsLocalization.Away.lift (algebraMap A (integralClosure A L) f) hfR (algebraMap Af Bf (algebraMap A Af a))
    rw [hcAB, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    exact (hjB a).symm

  have hinjA : Function.Injective (algebraMap A OX) := Subalgebra.inclusion_injective hAOX
  haveI : IsLocalization ((IsUnit.submonoid OX).comap (algebraMap (Af) OX)) OX := by
    refine isLocalization_unitsComap_of_surj (away_lift_injective f hfA (algebraMap A OX) hinjA hfS) fun t => ?_
    have ht : (t : K) ∈ localizationSet k A P := by rw [← hOX]; exact t.2
    obtain ⟨a, b, hb, hab⟩ := ht
    refine ⟨algebraMap A _ a, algebraMap A _ b, ?_, ?_⟩
    · change IsUnit (IsLocalization.Away.lift f hfS (algebraMap A _ b))
      rw [IsLocalization.Away.lift_eq]
      exact IsLocalization.map_units OX (⟨b, hb⟩ : P.primeCompl)
    · change t * IsLocalization.Away.lift f hfS (algebraMap A _ b) =
        IsLocalization.Away.lift f hfS (algebraMap A _ a)
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      apply Subtype.ext
      have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_notMem hb
      change (t : K) * (b : K) = (a : K)
      rw [hab, div_mul_cancel₀ _ hb0]
  have hinjB : Function.Injective jB := fun x y h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  have hfB : algebraMap A (integralClosure A L) f ≠ 0 := fun h => by
    have h1 : ((algebraMap A (integralClosure A L) f : integralClosure A L) : L) = 0 := by rw [h]; rfl
    have h2 : ((algebraMap A (integralClosure A L) f : integralClosure A L) : L) = algebraMap K L (f : K) := rfl
    rw [h2] at h1
    exact hfA (Subtype.ext (by simpa using h1))
  haveI : IsLocalization
      ((IsUnit.submonoid O).comap (algebraMap (Bf) O)) O := by
    refine isLocalization_unitsComap_of_surj (away_lift_injective _ hfB jB hinjB hfR) fun t => ?_
    have ht : (t : L) ∈ localizationSet k (integralClosureIn k A L) Q := by rw [← hO]; exact t.2
    obtain ⟨a, b, hb, hab⟩ := ht
    let a' : integralClosure A L := ⟨(a : L), a.2⟩
    let b' : integralClosure A L := ⟨(b : L), b.2⟩
    have hb'u : jB b' = algebraMap (integralClosureIn k A L) O b := Subtype.ext rfl
    refine ⟨algebraMap (integralClosure A L) _ a', algebraMap (integralClosure A L) _ b', ?_, ?_⟩
    · change IsUnit (IsLocalization.Away.lift _ hfR (algebraMap (integralClosure A L) _ b'))
      rw [IsLocalization.Away.lift_eq, hb'u]
      exact IsLocalization.map_units O (⟨b, hb⟩ : Q.primeCompl)
    · change t * IsLocalization.Away.lift _ hfR (algebraMap (integralClosure A L) _ b') =
        IsLocalization.Away.lift _ hfR (algebraMap (integralClosure A L) _ a')
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      apply Subtype.ext
      have hb0 : (b : L) ≠ 0 := coe_ne_zero_of_notMem hb
      change (t : L) * (b : L) = (a : L)
      rw [hab, div_mul_cancel₀ _ hb0]
  obtain ⟨hflat, hm⟩ := flat_and_map_maximalIdeal_of_etale_localizations (Af := Af)
    (Bf := Bf) (S := OX) (R := O)
    ((IsUnit.submonoid OX).comap (algebraMap (Af) OX))
    ((IsUnit.submonoid O).comap (algebraMap (Bf) O))
  haveI := hflat
  haveI : Algebra.FormallyEtale OX O := formallyEtale_of_localizations_of_etale (Af := Af)
    (Bf := Bf) (S := OX) (R := O)
    ((IsUnit.submonoid OX).comap (algebraMap (Af) OX))
    ((IsUnit.submonoid O).comap (algebraMap (Bf) O))

  haveI : IsScalarTower k OX O := IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext (by
    change algebraMap k L c = algebraMap K L (algebraMap k K c)
    exact IsScalarTower.algebraMap_apply k K L c))
  haveI : IsScalarTower OX O L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k OX L := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap k L c = algebraMap K L (algebraMap k K c)
    exact IsScalarTower.algebraMap_apply k K L c)
  let VS : Derivation k OX OX := derivationRestrictSubalgebra OX θ hθ
  let W : Derivation k O L := V.compAlgebraMap O
  have hW : ∀ s, W (algebraMap OX O s) = algebraMap OX L (VS s) := fun s => by
    change V (algebraMap K L s) = algebraMap K L (θ s)
    exact hV s
  obtain ⟨V', hV'⟩ := derivation_mem_range_of_formallyEtale (k := k) (S := OX) (R := O) (M := L) VS W hW
  have hV'c : ∀ r : O, ((V' r : O) : L) = V r := fun r => (hV' r).symm
  have hVO : ∀ a ∈ O, V a ∈ O := fun a ha => by
    rw [← hV'c ⟨a, ha⟩]; exact (V' _).2
  have hgS : Statement.RankOne.IsLogCanonical k VS :=
    (good_maximalIdeal_iff_isGood VS).mp ((isLogCanonicalAt_iff_good OX θ VS (fun _ => rfl)).mp hgood)
  have hgR : Statement.RankOne.IsLogCanonical k V' := isGood_of_flat_map_maximalIdeal hm V' VS (fun s => Subtype.ext (by
    rw [hV'c]
    change V (algebraMap K L s) = algebraMap K L (θ s)
    exact hV s)) hgS
  exact ⟨hVO, (isLogCanonicalAt_iff_good O V V' hV'c).mpr ((good_maximalIdeal_iff_isGood V').mpr hgR)⟩

theorem isLogCanonicalAt_transfer_of_awayMap_etale (A : Subalgebra k K) (P : Ideal A) [hP : P.IsPrime] (OX : Subalgebra k K)
    (hOX : (OX : Set K) = localizationSet k A P)
    (Q : Ideal (integralClosureIn k A L)) [hQ : Q.IsPrime] (O : Subalgebra k L)
    (hO : (O : Set L) = localizationSet k (integralClosureIn k A L) Q) (hres : comapBaseField k K O = OX)
    (f : A) (hfP : f ∉ P) (het : (Localization.awayMap (algebraMap A (integralClosure A L)) f).Etale)
    (θ : Derivation k K K) (hθ : ∀ a ∈ OX, θ a ∈ OX) (hgood : IsLogCanonicalAt k OX θ)
    (V : Derivation k L L) (hV : ∀ a : K, V (algebraMap K L a) = algebraMap K L (θ a)) :
    (∀ a ∈ O, V a ∈ O) ∧ IsLogCanonicalAt k O V := by
  letI : Algebra (Localization.Away f) (Localization.Away (algebraMap A (integralClosure A L) f)) :=
    (Localization.awayMap (algebraMap A (integralClosure A L)) f).toAlgebra
  exact isLogCanonicalAt_transfer_of_etale_away A P OX hOX Q O hO hres f hfP (Localization.Away f)
    (Localization.Away (algebraMap A (integralClosure A L) f)) het
    (fun a => by simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq])
    θ hθ hgood V hV

end Foliation.Curves.GaloisCharts
