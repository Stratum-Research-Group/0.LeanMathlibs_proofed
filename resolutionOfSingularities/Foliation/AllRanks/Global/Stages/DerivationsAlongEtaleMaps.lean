import Foliation.AllRanks.Global.Stages.PullbackIdealQuasiCoherence
import Foliation.AllRanks.Global.Stages.CentreLiesOverNonEtaleLocus
import Foliation.AllRanks.Global.Stages.InitialSystemZigzag
import Foliation.AllRanks.Global.Stages.TangentChartCombinationProved
import Foliation.AllRanks.Global.Stages.DerivationsPreserveCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleChartTransfer

open Compat.Torification Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep Stages

set_option linter.style.haveILetI false

universe u

section Der

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_mapsTo_of_formallyEtale_algebra {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C] [Algebra A C]
    [IsScalarTower k A C] [Algebra.FormallyEtale A C] [Algebra C E] [Algebra A E] [IsScalarTower A C E]
    [IsScalarTower k C E] (hA : Function.Injective (algebraMap A E))
    (θ : Derivation k E E) (hθ : ∀ a : A, θ (algebraMap A E a) ∈ Set.range (algebraMap A E)) :
    ∀ c : C, θ (algebraMap C E c) ∈ Set.range (algebraMap C E) := by
  haveI : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply A C E, ← IsScalarTower.algebraMap_apply k A C,
      ← IsScalarTower.algebraMap_apply k C E])
  have hs : ∀ (r : k) (x : A), algebraMap A E (r • x) = r • algebraMap A E x := fun r x => by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  choose δ hδ using hθ
  let DA : Derivation k A A :=
    { toFun := δ
      map_add' := fun a b => hA (by rw [map_add, hδ, hδ, hδ, map_add, map_add])
      map_smul' := fun r a => hA (by
        rw [hδ, RingHom.id_apply, hs, hs, θ.map_smul, hδ])
      map_one_eq_zero' := hA (by
        show algebraMap A E (δ 1) = algebraMap A E 0
        rw [hδ, map_one, Derivation.map_one_eq_zero, map_zero])
      leibniz' := fun a b => hA (by
        show algebraMap A E (δ (a * b)) = algebraMap A E (a • δ b + b • δ a)
        rw [hδ, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, hδ, hδ]) }
  have hDA : ∀ a, algebraMap A E (DA a) = θ (algebraMap A E a) := hδ
  obtain ⟨D', hD'⟩ := derivation_ext_of_formallyEtale (R := k) (S := A) (T := C) (M := C)
    ((Algebra.linearMap A C).compDer DA)
  let W : Derivation k C E := θ.compAlgebraMap C - (Algebra.linearMap C E).compDer D'
  have hW : ∀ a : A, W (algebraMap A C a) = 0 := by
    intro a
    have h1 := congrArg (fun D : Derivation k A C => D a) hD'
    simp only [Derivation.compAlgebraMap_apply, Derivation.coe_comp, LinearMap.coe_comp, Function.comp_apply,
      Algebra.linearMap_apply] at h1
    show θ (algebraMap C E (algebraMap A C a)) - algebraMap C E (D' (algebraMap A C a)) = 0
    rw [h1]
    change θ (algebraMap C E (algebraMap A C a)) - algebraMap C E (algebraMap A C (DA a)) = 0
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hDA, sub_self]
  have hW0 := derivation_eq_zero_of_formallyUnramified_module (R := k) (S := A) (T := C) (M := E) W hW
  intro c
  refine ⟨D' c, ?_⟩
  have := congrArg (fun D : Derivation k C E => D c) hW0
  simp only [W, Derivation.sub_apply, Derivation.compAlgebraMap_apply, Derivation.coe_comp, LinearMap.coe_comp,
    Function.comp_apply, Algebra.linearMap_apply, Derivation.zero_apply, sub_eq_zero] at this
  exact this.symm

theorem derivation_mapsTo_of_formallyEtale {A C : Subalgebra k E} (h : A ≤ C)
    (hfe : @Algebra.FormallyEtale A C _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra)
    (θ : Derivation k E E) (hθ : ∀ a ∈ A, θ a ∈ A) : ∀ x ∈ C, θ x ∈ C := by
  letI : Algebra A C := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.FormallyEtale A C := hfe
  haveI : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x hx
  obtain ⟨c', hc'⟩ := derivation_mapsTo_of_formallyEtale_algebra (k := k) (A := A) (C := C) Subtype.val_injective θ
    (fun a => ⟨⟨θ a, hθ a a.2⟩, rfl⟩) ⟨x, hx⟩
  rw [show algebraMap C E ⟨x, hx⟩ = x from rfl] at hc'
  rw [← hc']; exact c'.2

theorem derivation_mapsTo_of_isEtaleOver {A C : Subalgebra k E} (h : IsEtaleOver A C) (θ : Derivation k E E)
    (hθ : ∀ a ∈ A, θ a ∈ A) : ∀ x ∈ C, θ x ∈ C := by
  obtain ⟨hle, het⟩ := h
  refine derivation_mapsTo_of_formallyEtale hle ?_ θ hθ
  letI : Algebra A C := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.Etale A C := het
  infer_instance

def conjDerivation (K : IntermediateField k E) (σ : E ≃ₐ[K] E) (η : Derivation k E E) : Derivation k E E where
  toFun x := σ (η (σ.symm x))
  map_add' x y := by simp
  map_smul' r x := by
    show σ (η (σ.symm (r • x))) = r • σ (η (σ.symm x))
    have h1 : σ.symm (r • x) = r • σ.symm x := map_smul (σ.symm.toAlgHom.restrictScalars k) r x
    have h2 : σ (r • η (σ.symm x)) = r • σ (η (σ.symm x)) := map_smul (σ.toAlgHom.restrictScalars k) r _
    rw [h1, η.map_smul, h2]
  map_one_eq_zero' := by
    show σ (η (σ.symm 1)) = 0
    rw [map_one, Derivation.map_one_eq_zero, map_zero]
  leibniz' x y := by
    show σ (η (σ.symm (x * y))) = x • σ (η (σ.symm y)) + y • σ (η (σ.symm x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem conjDerivation_apply (K : IntermediateField k E) (σ : E ≃ₐ[K] E) (η : Derivation k E E) (x : E) :
    EtaleChartTransfer.conjDerivation K σ η x = σ (η (σ.symm x)) := rfl

theorem conjDerivation_mapsTo_autImage (K : IntermediateField k E) (σ : E ≃ₐ[K] E) (η : Derivation k E E) {C : Subalgebra k E}
    (hη : ∀ c ∈ C, η c ∈ C) : ∀ y ∈ autImage K σ C, EtaleChartTransfer.conjDerivation K σ η y ∈ autImage K σ C := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨η z, hη z hz, ?_⟩
  show σ (η z) = σ (η (σ.symm (σ z)))
  rw [AlgEquiv.symm_apply_apply]

end Der

section Loc

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_mem_ideal_of_local {B : Subalgebra k E} (I : Ideal B) (x : E)
    (h : ∀ P : Ideal B, P.IsPrime → ∃ b : B, b ∉ P ∧ ∃ y ∈ I, (b : E) * x = (y : E)) :
    ∃ y ∈ I, x = (y : E) := by
  let J : Ideal B :=
    { carrier := {b | ∃ y ∈ I, (b : E) * x = (y : E)}
      add_mem' := by
        rintro a b ⟨y, hy, hay⟩ ⟨z, hz, hbz⟩
        exact ⟨y + z, I.add_mem hy hz, by rw [Subalgebra.coe_add, add_mul, hay, hbz, Subalgebra.coe_add]⟩
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      smul_mem' := by
        rintro c b ⟨y, hy, hby⟩
        exact ⟨c * y, I.mul_mem_left c hy, by
          rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc, hby, Subalgebra.coe_mul]⟩ }
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨b, hbM, hb⟩ := h M hM.isPrime
    exact hbM (hJM hb)
  have h1 : (1 : B) ∈ J := by rw [hJ]; exact Submodule.mem_top
  obtain ⟨y, hy, hxy⟩ := h1
  exact ⟨y, hy, by simpa using hxy⟩

theorem mem_of_forall_mem_locE {B : Subalgebra k E} {x : E} (h : ∀ Q : Ideal B, Q.IsPrime → x ∈ locE B Q) : x ∈ B := by
  obtain ⟨y, -, hxy⟩ := exists_mem_ideal_of_local (B := B) ⊤ x (fun P hP => by
    obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hP).1 (h P hP)
    have hb0 : (b : E) ≠ 0 := fun h0 => hb (by
      rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
    exact ⟨b, hb, a, Submodule.mem_top, by rw [hab]; field_simp⟩)
  rw [hxy]; exact y.2

theorem derivation_mapsTo_locE {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) (θ : Derivation k E E)
    (hθ : ∀ b ∈ B, θ b ∈ B) : ∀ x ∈ locE B Q, θ x ∈ locE B Q := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hQ).1 hx
  have hb0 : (b : E) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact Q.zero_mem)
  have hbinv : (b : E)⁻¹ ∈ locE B Q := InitialCharts.inv_mem_localizationAt hb
  have hle : B ≤ locE B Q := InitialCharts.le_localizationAt B Q
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine (locE B Q).add_mem ((locE B Q).mul_mem (hle a.2) ((locE B Q).mul_mem
    ((locE B Q).neg_mem ((locE B Q).pow_mem hbinv 2)) (hle (hθ b b.2))))
    ((locE B Q).mul_mem hbinv (hle (hθ a a.2)))

end Loc

section Frac

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_mapsTo_fracE_of_algebraic [CharZero k] (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E)
    {B Bi : Subalgebra k E} (hBBi : B ≤ Bi) (hKB : ∀ a : K, (a : E) ∈ fracE B) (θ : Derivation k E E)
    (hθ : ∀ b ∈ B, θ b ∈ B) : ∀ x ∈ Bi, θ x ∈ fracE Bi := by
  intro x hx
  let L0 : IntermediateField k E := InvariantIdeals.fractionFieldIn B
  let L : IntermediateField k E := InvariantIdeals.fractionFieldIn Bi
  have hL0 : ∀ y ∈ L0, θ y ∈ L0 := fun y hy => InvariantIdeals.der_mem_fractionFieldIn B θ hθ hy
  have hle : L0 ≤ L := IntermediateField.adjoin.mono k _ _ (fun y hy => hBBi hy)
  have hKL0 : K ≤ L0 := by
    intro y hy
    obtain ⟨a, ha, b, hb, -, hab⟩ := hKB ⟨y, hy⟩
    rw [show y = a / b from hab]
    exact L0.div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem B ha) (InvariantIdeals.mem_fractionFieldIn_of_mem B hb)
  letI : Algebra L0 L := (IntermediateField.inclusion hle).toAlgebra
  haveI : IsScalarTower k L0 L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower L0 L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra K L0 := (IntermediateField.inclusion hKL0).toAlgebra
  haveI : IsScalarTower K L0 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : CharZero L0 := charZero_of_injective_algebraMap (algebraMap k L0).injective
  haveI : Algebra.IsAlgebraic L0 L := ⟨fun y => by
    have h1 : IsAlgebraic L0 ((y : L) : E) := IsAlgebraic.tower_top L0 (hKE.isAlgebraic (y : E))
    exact (isAlgebraic_algebraMap_iff (Subtype.val_injective)).1 h1⟩
  haveI : Algebra.IsSeparable L0 L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale L0 L := Algebra.FormallyEtale.of_isSeparable (K := L0) (L := L)
  obtain ⟨z, hz⟩ := derivation_mapsTo_of_formallyEtale_algebra (k := k) (A := L0) (C := L) Subtype.val_injective θ
    (fun a => ⟨⟨θ a, hL0 a a.2⟩, rfl⟩) ⟨x, InvariantIdeals.mem_fractionFieldIn_of_mem Bi hx⟩
  have hzL : θ x ∈ L := by
    rw [show algebraMap L E ⟨x, InvariantIdeals.mem_fractionFieldIn_of_mem Bi hx⟩ = x from rfl] at hz
    rw [← hz]; exact z.2
  obtain ⟨r, hr, s, hs, hrs⟩ := InvariantIdeals.exists_div_of_mem_fractionFieldIn hzL
  by_cases hs0 : s = 0
  · refine ⟨0, Bi.zero_mem, 1, Bi.one_mem, one_ne_zero, ?_⟩
    rw [hrs, hs0, div_zero, zero_div]
  · exact ⟨r, hr, s, hs, hs0, hrs⟩

end Frac

end Foliation.AllRanks.Global.Stages.EtaleChartTransfer
