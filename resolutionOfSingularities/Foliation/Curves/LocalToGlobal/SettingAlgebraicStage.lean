import Foliation.Curves.LocalToGlobal.StrictHenselianSetting
import Foliation.Curves.LocalToGlobal.AmbientFrameSetup
import Foliation.Curves.LocalToGlobal.PointValuation
import Foliation.Curves.LocalToGlobal.ResidueFieldValuation
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

def emptyTower (Ω : Type u) : BlockTower Ω := ⟨0, Fin.elim0, fun j => Fin.elim0 j⟩

def IsSettingOverPoint {k K : Type u} [Field k] [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K) (A₀ : Subalgebra k K)
    {Ω E : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E) (ι : K →ₐ[k] E) : Prop :=
  CharZero k ∧ IsStandardFramedSetup S.residueField S.frame ∧ IsAlgClosed E ∧ Algebra.IsAlgebraic S.functionField E ∧
  S.functionField.FG ∧ (S.affineRing : Set E) ⊆ S.functionField ∧ S.affineRing.FG ∧ (∀ x ∈ S.functionField, ∃ a ∈ S.affineRing, ∃ b ∈ S.affineRing, b ≠ 0 ∧ x = a / b) ∧
  S.centrePrime.IsPrime ∧ (S.localRing : Set E) = {z | ∃ a b : S.affineRing, b ∉ S.centrePrime ∧ z = (a : E) / (b : E)} ∧
  IsIntegrallyClosed S.localRing ∧ ringKrullDim S.localRing = S.dim ∧
  (∀ h ∈ S.localRing, S.residueMap h ∈ S.residueField) ∧ (∀ a ∈ S.residueField, ∃ h ∈ S.localRing, S.residueMap h = a) ∧
  (∀ a ∈ S.localRing, ∀ b ∈ S.localRing, S.residueMap (a + b) = S.residueMap a + S.residueMap b) ∧
  (∀ a ∈ S.localRing, ∀ b ∈ S.localRing, S.residueMap (a * b) = S.residueMap a * S.residueMap b) ∧
  (∀ c : k, S.residueMap (algebraMap k E c) = algebraMap k Ω c) ∧
  (∀ h ∈ S.localRing, S.residueMap h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ S.localRing)) ∧

  (∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x) ∧ S.affineRing = A₀.map ι ∧ S.localRing = w.R.map ι ∧
  (∀ a ∈ A₀, ‖S.residueMap (ι a)‖ = w.v a)

theorem exists_isSettingOverPoint {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (l : K)
    (w : Desingularization.LogRegularModels.SeminormPoint k K) (A₀ : Subalgebra k K) (hA : Desingularization.LogRegularModels.IsAffineChart A₀) (hξ : w.R ∈ Desingularization.LogRegularModels.spec A₀)
    (hnt : ∃ a ∈ w.R, w.v a ≠ 0 ∧ w.v a ≠ 1) :
    ∃ (Ω E : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (_ : Field E)
      (_ : Algebra k E) (S : StrictHenselianSetting k Ω E) (ι : K →ₐ[k] E), IsSettingOverPoint w A₀ S ι ∧
        ∀ a : K, S.foliationDerivation (ι a) = ι (l * D a) := by
  classical
  obtain ⟨p, hp, hwR⟩ := hξ
  haveI := hp
  haveI : IsLocalRing w.R := pt_isLocalRing w
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨Ω, iN, iU, iA, ιT, Fr, hStd, hnorm⟩ :=
    exists_ambient_frame_of_fg (residueField_fg_of_localizationAt w A₀ hA.1 p hwR) (residueNegLogAddValuation w) (residueNegLogAddValuation_algebraMap_eq_zero w) (exists_residueNegLogAddValuation_ne_zero w hnt)
  let E := AlgebraicClosure K
  let ι : K →ₐ[k] E := IsScalarTower.toAlgHom k K E
  have hιinj : Function.Injective ι := ι.toRingHom.injective

  let D0 : Derivation k K E := (Algebra.linearMap K E).compDer (l • D)
  obtain ⟨Dc, hDc, -⟩ := Algebra.derivationExtendsUniquelyAlgebraic k K E E D0

  haveI : IsNoetherianRing w.R := hwR ▸ isNoetherianRing_localizationAt A₀ hA p
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := w.R))
  have hmt : m ≠ ⊤ := by rintro rfl; exact ringKrullDim_ne_top (R := w.R) hm.symm
  obtain ⟨e, rfl⟩ := ENat.ne_top_iff_exists.mp hmt

  let eR := Subalgebra.equivMapOfInjective w.R ι hιinj
  let eA := Subalgebra.equivMapOfInjective A₀ ι hιinj

  let res : E → Ω := fun h => if hh : ∃ z : w.R, ι z = h then ιT (IsLocalRing.residue w.R hh.choose) else 0
  have res_ι : ∀ z : w.R, res (ι z) = ιT (IsLocalRing.residue w.R z) := by
    intro z
    have hh : ∃ z' : w.R, ι z' = ι z := ⟨z, rfl⟩
    simp only [res, dif_pos hh]
    have : hh.choose = z := Subtype.ext (hιinj hh.choose_spec)
    rw [this]
  let S : StrictHenselianSetting k Ω E :=
    { residueField := ιT.fieldRange, frame := Fr, thickTower := emptyTower Ω, denseBlockLength := 0, denseBlock := Fin.elim0, extendedTower := emptyTower Ω,
      functionField := ι.fieldRange, affineRing := A₀.map ι, centrePrime := Ideal.map eA p, localRing := w.R.map ι, residueMap := res, dim := e, numRoots := 0,
      rootDegree := 0, regularParams := fun _ => 0, kummerNormalization := ⊥, strictHenselization := ⊥, residueEval := fun _ => 0, foliationDerivation := Dc, divisorExponent := fun _ => 0,
      blockPosition := fun _ => 0, monomialCoordLift := fun _ => 0, transcendentalCoordLift := fun _ => 0, towerCoordLift := fun _ => 0, block := fun _ => 0,
      connectionCoeff := fun _ => 0 }
  refine ⟨Ω, E, iN, iU, iA, inferInstance, inferInstance, S, ι, ⟨inferInstance, hStd, inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩, ?_⟩
  ·
    show Algebra.IsAlgebraic ι.fieldRange E
    letI : Algebra K ι.fieldRange := (AlgEquiv.ofInjectiveField ι).toAlgHom.toRingHom.toAlgebra
    haveI : IsScalarTower K ι.fieldRange E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    constructor
    intro x
    exact IsAlgebraic.extendScalars (AlgEquiv.ofInjectiveField ι).injective (Algebra.IsAlgebraic.isAlgebraic x)
  ·
    obtain ⟨s, hs⟩ := hA.1
    have htop : IntermediateField.adjoin k (s : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 x
      rw [← hs] at ha hb
      exact IntermediateField.div_mem _ (IntermediateField.algebra_adjoin_le_adjoin k _ ha)
        (IntermediateField.algebra_adjoin_le_adjoin k _ hb)
    refine ⟨s.image ι, ?_⟩
    show IntermediateField.adjoin k ((s.image ι : Finset E) : Set E) = ι.fieldRange
    rw [Finset.coe_image, AlgHom.fieldRange_eq_map, ← htop, IntermediateField.adjoin_map]
  ·
    intro x hx
    obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.mp hx
    exact AlgHom.mem_fieldRange.mpr ⟨a, rfl⟩
  ·
    exact hA.1.map ι
  ·
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 y
    exact ⟨ι a, Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩, ι b, Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩,
      (map_ne_zero_iff _ hιinj).mpr hb0, map_div₀ ι a b⟩
  ·
    exact Ideal.map_isPrime_of_equiv eA
  ·
    have heA : ∀ x : A₀, ((eA x : A₀.map ι) : E) = ι x := fun _ => rfl
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hz
      have hy' : y ∈ (Desingularization.LogRegularModels.localizationAt A₀ p : Set K) := hwR ▸ hy
      rw [coe_localizationAt_eq_fractions] at hy'
      obtain ⟨a, b, hb, rfl⟩ := hy'
      refine ⟨eA a, eA b, ?_, ?_⟩
      · rw [Ideal.mem_map_of_equiv]
        rintro ⟨x, hx, hxe⟩
        exact hb (eA.injective hxe ▸ hx)
      · rw [heA, heA, map_div₀]
    · rintro ⟨a', b', hb', rfl⟩
      have ha : (a' : E) = ι (eA.symm a') := by rw [← heA, AlgEquiv.apply_symm_apply]
      have hb : (b' : E) = ι (eA.symm b') := by rw [← heA, AlgEquiv.apply_symm_apply]
      have hbp : eA.symm b' ∉ p := by
        intro h
        apply hb'
        rw [Ideal.mem_map_of_equiv]
        exact ⟨_, h, AlgEquiv.apply_symm_apply _ _⟩
      refine Subalgebra.mem_map.mpr ⟨((eA.symm a' : A₀) : K) / ((eA.symm b' : A₀) : K), ?_, ?_⟩
      · have : ((eA.symm a' : A₀) : K) / ((eA.symm b' : A₀) : K) ∈ (Desingularization.LogRegularModels.localizationAt A₀ p : Set K) := by
          rw [coe_localizationAt_eq_fractions]; exact ⟨_, _, hbp, rfl⟩
        exact hwR ▸ this
      · rw [map_div₀, ← ha, ← hb]
  ·
    haveI : IsIntegrallyClosed w.R := hwR ▸ isIntegrallyClosed_localizationAt A₀ hA p
    exact IsIntegrallyClosed.of_equiv eR.toRingEquiv
  ·
    show ringKrullDim (w.R.map ι) = _
    rw [← ringKrullDim_eq_of_ringEquiv eR.toRingEquiv, ← hm]
    rfl
  ·
    intro h hh
    obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hh
    show res (ι z) ∈ ιT.fieldRange
    rw [show ι z = ι ((⟨z, hz⟩ : w.R) : K) from rfl, res_ι]
    exact AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩
  ·
    intro a ha
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp ha
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨ι z, Subalgebra.mem_map.mpr ⟨z, z.2, rfl⟩, res_ι z⟩
  ·
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hb
    show res (ι x + ι y) = res (ι x) + res (ι y)
    have e := res_ι (⟨x, hx⟩ + ⟨y, hy⟩ : w.R)
    rw [map_add, map_add, ← res_ι, ← res_ι] at e
    rw [← map_add]
    exact e
  ·
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hb
    show res (ι x * ι y) = res (ι x) * res (ι y)
    have e := res_ι (⟨x, hx⟩ * ⟨y, hy⟩ : w.R)
    rw [map_mul, map_mul, ← res_ι, ← res_ι] at e
    rw [← map_mul]
    exact e
  ·
    intro c
    show res (algebraMap k E c) = algebraMap k Ω c
    rw [← ι.commutes c, show algebraMap k K c = ((algebraMap k w.R c : w.R) : K) from rfl, res_ι]
    exact ιT.commutes c
  ·
    intro h hh
    obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hh
    show res (ι z) = 0 ↔ (ι z = 0 ∨ (ι z)⁻¹ ∉ w.R.map ι)
    have hTinj : Function.Injective ιT := ιT.toRingHom.injective
    rw [show ι z = ι ((⟨z, hz⟩ : w.R) : K) from rfl, res_ι, map_eq_zero_iff ιT hTinj,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnitIn]
    have h1 : ι z = 0 ↔ z = 0 := map_eq_zero_iff ι hιinj
    have h2 : (ι z)⁻¹ ∈ w.R.map ι ↔ z⁻¹ ∈ w.R := by
      rw [← map_inv₀]
      constructor
      · intro h
        obtain ⟨y, hy, hye⟩ := Subalgebra.mem_map.mp h
        rwa [← hιinj hye]
      · intro h
        exact Subalgebra.mem_map.mpr ⟨_, h, rfl⟩
    show ¬ (z ∈ w.R ∧ z ≠ 0 ∧ z⁻¹ ∈ w.R) ↔ (ι z = 0 ∨ (ι z)⁻¹ ∉ w.R.map ι)
    rw [h1, h2]
    tauto
  ·
    intro x
    exact AlgHom.mem_fieldRange
  ·
    intro a ha
    have haR : a ∈ w.R := (hwR ▸ le_localizationAt A₀ p : A₀ ≤ w.R) ha
    show ‖res (ι a)‖ = w.v a
    rw [show ι a = ι ((⟨a, haR⟩ : w.R) : K) from rfl, res_ι, hnorm, residueNegLogAddValuation_residue,
      expNegWithTop_negLog (w.nonneg a)]
  ·
    intro a
    show Dc (ι a) = ι (l * D a)
    have h := congrArg (fun D' : Derivation k K E => D' a) hDc
    simp only [Derivation.compAlgebraMap_apply] at h
    rw [show ι a = algebraMap K E a from rfl, h]
    rfl

end Foliation.Curves.LocalToGlobal
