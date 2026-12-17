import Foliation.Curves.LocalToGlobal.HenselizationAlongValuationUniversal
import Foliation.Curves.LocalToGlobal.HenselisationOfNormalDomain
import Foliation.Curves.Local.Uniformization.SubalgebraInterField

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

theorem essentiallyEtale_comp_ringEquiv {P P' B : Type u} [CommRing P] [CommRing P'] [CommRing B] [Algebra P B]
    (σ : P' ≃+* P) (h : Foliation.Algebra.EssentiallyEtale P B) :
    @Foliation.Algebra.EssentiallyEtale P' B _ _ ((algebraMap P B).comp (σ : P' →+* P)).toAlgebra := by
  obtain ⟨E', _, _, hEt, q, hq, ⟨iso⟩⟩ := h
  letI : Algebra P' P := (σ : P' →+* P).toAlgebra
  letI : Algebra P' E' := ((algebraMap P E').comp (σ : P' →+* P)).toAlgebra
  letI : Algebra P' B := ((algebraMap P B).comp (σ : P' →+* P)).toAlgebra
  haveI : IsScalarTower P' P E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale P' P := Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := σ) fun _ => rfl)
  haveI : Algebra.Etale P' E' := Algebra.Etale.comp P' P E'
  refine ⟨E', inferInstance, inferInstance, inferInstance, q, hq,
    ⟨AlgEquiv.ofRingEquiv (f := iso.toRingEquiv) fun a => ?_⟩⟩
  have e1 : algebraMap P' (Localization.AtPrime q) a = algebraMap P (Localization.AtPrime q) (σ a) := by
    rw [IsScalarTower.algebraMap_apply P' E' (Localization.AtPrime q),
      IsScalarTower.algebraMap_apply P E' (Localization.AtPrime q)]; rfl
  show iso (algebraMap P' (Localization.AtPrime q) a) = algebraMap P B (σ a)
  rw [e1, AlgEquiv.commutes]

theorem localIndEtale_comp_ringEquiv {P P' R : Type u} [CommRing P] [CommRing P'] [CommRing R] [Algebra P R]
    (σ : P' ≃+* P) (h : Foliation.Algebra.LocalIndEtale P R) :
    @Foliation.Algebra.LocalIndEtale P' R _ _ ((algebraMap P R).comp (σ : P' →+* P)).toAlgebra := by
  obtain ⟨hl, ι, Rα, hdir, hcov, hR⟩ := h
  letI : Algebra P' R := ((algebraMap P R).comp (σ : P' →+* P)).toAlgebra
  let Rα' : ι → Subalgebra P' R := fun i =>
    { carrier := Rα i
      mul_mem' := fun ha hb => (Rα i).mul_mem ha hb
      add_mem' := fun ha hb => (Rα i).add_mem ha hb
      algebraMap_mem' := fun a => (Rα i).algebraMap_mem (σ a) }
  refine ⟨⟨fun a ha => ?_⟩, ι, Rα', fun i j => ?_, hcov, fun i => ⟨?_, ?_⟩⟩
  · have : IsUnit (σ a) := hl.map_nonunit _ ha
    simpa using this.map (σ.symm : P →+* P')
  · obtain ⟨l, h1, h2⟩ := hdir i j
    exact ⟨l, fun x hx => h1 hx, fun x hx => h2 hx⟩
  · exact ⟨fun x hx => (hR i).1.map_nonunit (⟨x.1, x.2⟩ : Rα i) hx⟩
  · have h0 := Foliation.Curves.LocalToGlobal.essentiallyEtale_comp_ringEquiv σ (hR i).2
    letI : Algebra P' (Rα i) := ((algebraMap P (Rα i)).comp (σ : P' →+* P)).toAlgebra
    let f0 : Rα i ≃+* Rα' i :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact Foliation.Curves.Local.Uniformization.essentiallyEtale_of_algEquiv h0 (AlgEquiv.ofRingEquiv (f := f0) fun a => rfl)

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_valuationSubring_dominating (O : Subalgebra k E) [IsLocalRing O] :
    ∃ V : ValuationSubring E, (∀ s ∈ O, s ∈ V) ∧ (∀ s ∈ O, V.valuation s = 1 → s⁻¹ ∈ O) ∧
      ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1 := by
  let A : LocalSubring E := @LocalSubring.mk E _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨V, hAV⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hlocal⟩ := LocalSubring.le_def.1 hAV
  have hS : ∀ s ∈ O, s ∈ V := fun s hs => hle hs
  have hinvV : ∀ x : E, V.valuation x = 1 → x⁻¹ ∈ V := fun x h1 => by
    rw [← Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem, map_inv₀, h1, inv_one]
  refine ⟨V, hS, fun s hs h1 => ?_, fun c hc => ?_⟩
  · have hs0 : s ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
    have hu : IsUnit (Subring.inclusion hle (⟨s, hs⟩ : O.toSubring)) :=
      IsUnit.of_mul_eq_one (⟨s⁻¹, hinvV s h1⟩ : V.toLocalSubring.toSubring)
        (Subtype.ext (mul_inv_cancel₀ hs0))
    obtain ⟨t, ht⟩ := (hlocal.map_nonunit _ hu).exists_right_inv
    have e : s * (t : E) = 1 := congrArg Subtype.val ht
    rw [← eq_inv_of_mul_eq_one_right e]
    exact t.2
  · have h1 : algebraMap k E c ∈ V := hS _ (O.algebraMap_mem c)
    have h2 : (algebraMap k E c)⁻¹ ∈ V := by rw [← map_inv₀]; exact hS _ (O.algebraMap_mem c⁻¹)
    refine Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 h1) ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 h2) ?_
    rw [← _root_.map_mul, mul_inv_cancel₀ ((_root_.map_ne_zero_iff _ (algebraMap k E).injective).2 hc), _root_.map_one]

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Foliation.Curves.LocalToGlobal

theorem existsHenselizationOfNormalLocalDomain_holds : ExistsHenselizationOfNormalLocalDomain.{u} := by
  intro k C _ _ _ _ _ _ _
  classical
  let K := FractionRing C
  let E := AlgebraicClosure K
  letI algkE : Algebra k E := ((algebraMap C E).comp (algebraMap k C)).toAlgebra
  have hj : Function.Injective (algebraMap C E) := by
    rw [IsScalarTower.algebraMap_eq C K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective C K)
  let jA : C →ₐ[k] E := { algebraMap C E with commutes' := fun c => rfl }
  let O : Subalgebra k E := jA.range
  let e : C ≃ₐ[k] O := AlgEquiv.ofInjective jA hj
  haveI : IsLocalRing O := IsLocalRing.of_surjective' (e : C →+* O) e.surjective
  haveI hOn : IsIntegrallyClosed O := IsIntegrallyClosed.of_equiv e.toRingEquiv
  obtain ⟨V, hS, hdom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating O
  have hac : IsAlgClosed E := inferInstance
  have hIE := localIndEtale_henselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS) (hSn := hOn) hdom
  letI algOH : Algebra O (henselizationAlongValuation hac htriv O hS hOn) :=
    (Subalgebra.inclusion (le_henselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS) (hSn := hOn))).toRingHom.toAlgebra
  letI algCH : Algebra C (henselizationAlongValuation hac htriv O hS hOn) :=
    ((algebraMap O (henselizationAlongValuation hac htriv O hS hOn)).comp (e.toRingEquiv : C →+* O)).toAlgebra
  have hcoe : ∀ c : C, ((algebraMap C (henselizationAlongValuation hac htriv O hS hOn) c : henselizationAlongValuation hac htriv O hS hOn) : E) =
      algebraMap C E c := fun c => rfl
  have hlocCH : IsLocalHom (algebraMap C (henselizationAlongValuation hac htriv O hS hOn)) := by
    refine ⟨fun c hc => ?_⟩
    have h1 : V.valuation (algebraMap C E c) = 1 := by rw [← hcoe]; exact (isUnit_henselizationAlongValuation_iff _).1 hc
    have hu : IsUnit (e c) := by
      refine IsUnit.of_mul_eq_one (⟨(algebraMap C E c)⁻¹, hdom _ (e c).2 h1⟩ : O) (Subtype.ext ?_)
      show algebraMap C E c * (algebraMap C E c)⁻¹ = 1
      exact mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)
    simpa using hu.map (e.symm : O →+* C)
  have hvO : ∀ s : O, IsUnit s ↔ V.valuation (s : E) = 1 := by
    intro s
    constructor
    · rintro ⟨u, rfl⟩
      have e1 : V.valuation ((u : O) : E) * V.valuation (((u⁻¹ : Oˣ) : O) : E) = 1 := by
        rw [← _root_.map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, _root_.map_one]
      exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hS _ (u : O).2))
        ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hS _ ((u⁻¹ : Oˣ) : O).2)) e1
    · intro h1
      exact IsUnit.of_mul_eq_one (⟨(s : E)⁻¹, hdom _ s.2 h1⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)))
  refine ⟨henselizationAlongValuation hac htriv O hS hOn, inferInstance, algCH, ⟨henselianLocalRing_henselizationAlongValuation, hlocCH, ?_⟩, inferInstance, ?_, ?_, ?_⟩
  · intro B _ _ _ hB
    let φ : O →+* B := (algebraMap C B).comp (e.symm.toRingEquiv : O →+* C)
    have hφ : IsLocalForValuation V φ := by
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have hnu : ¬ IsUnit s := fun hu => (hvO s).1 hu ▸ hs |>.false
        have hnu' : ¬ IsUnit (e.symm s) := fun hu => hnu (by simpa using hu.map (e : C →+* O))
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact fun hu => hnu' (hB.map_nonunit _ hu)
      · exact ((hvO s).2 hs).map φ
    obtain ⟨ψ0, hext, hloc, huniq⟩ := henselizationAlongValuation_universal (hac := hac) (htriv := htriv) (hS := hS) (hSn := hOn) hφ
    have hψc : ∀ c : C, ψ0 (algebraMap C (henselizationAlongValuation hac htriv O hS hOn) c) = algebraMap C B c := by
      intro c
      have := hext (e c)
      simp only [φ, RingHom.comp_apply] at this
      rw [show (e.symm.toRingEquiv : O →+* C) (e c) = c from e.symm_apply_apply c] at this
      exact this
    let ψ : henselizationAlongValuation hac htriv O hS hOn →ₐ[C] B := { ψ0 with commutes' := hψc }
    have hvH : ∀ x : henselizationAlongValuation hac htriv O hS hOn, ¬ IsUnit x → V.valuation (x : E) < 1 := by
      intro x hx
      rw [isUnit_henselizationAlongValuation_iff] at hx
      exact lt_of_le_of_ne ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_henselizationAlongValuation x.2)) hx
    refine ⟨ψ, ⟨fun x hx => ?_⟩, fun ψ' hψ' => ?_⟩
    · by_contra hnx
      have hm := hloc x (hvH x hnx)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
      exact hm hx
    · have h1 : (ψ' : henselizationAlongValuation hac htriv O hS hOn →+* B) = ψ0 := by
        refine huniq _ (fun s => ?_) (fun x hx => ?_)
        · have e2 : (⟨(s : E), le_henselizationAlongValuation s.2⟩ : henselizationAlongValuation hac htriv O hS hOn) = algebraMap C _ (e.symm s) := by
            apply Subtype.ext
            show (s : E) = ((e (e.symm s) : O) : E)
            rw [e.apply_symm_apply]
          show ψ' ⟨(s : E), le_henselizationAlongValuation s.2⟩ = φ s
          rw [e2, AlgHom.commutes]; rfl
        · have hnx : ¬ IsUnit x := by rw [isUnit_henselizationAlongValuation_iff]; exact hx.ne
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          exact fun hu => hnx (hψ'.map_nonunit _ hu)
      ext x
      exact congrArg (fun f : henselizationAlongValuation hac htriv O hS hOn →+* B => f x) h1
  · refine ⟨fun x => ?_⟩
    let f : henselizationAlongValuation hac htriv O hS hOn →ₐ[C] E :=
      { (henselizationAlongValuation hac htriv O hS hOn).val.toRingHom with commutes' := fun c => rfl }
    have hx : IsAlgebraic C (f x) :=
      (IsFractionRing.isAlgebraic_iff C K E).2 (Algebra.IsAlgebraic.isAlgebraic _)
    exact (isAlgebraic_algHom_iff f (fun a b h => Subtype.ext h)).1 hx
  · intro a b hab
    apply hj
    have := congrArg Subtype.val hab
    exact this
  · exact Foliation.Curves.LocalToGlobal.localIndEtale_comp_ringEquiv e.toRingEquiv hIE

end Foliation.Curves.LocalToGlobal
