import Foliation.Curves.LocalToGlobal.StrictHenselisationResidueField

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E} [CharZero k]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem StrictHenselisationInClosure.exists_residueMap_strictHenselizationAlongValuation {Ω : Type u} [NormedField Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {hac : IsAlgClosed E} {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
    {S : Subalgebra k E} {hS : ∀ s ∈ S, s ∈ V} {hSn : IsIntegrallyClosed S} [IsLocalRing S]
    (hdom : ∀ s ∈ S, V.valuation s = 1 → s⁻¹ ∈ S)
    (κ : IntermediateField k Ω) (ρ : E → Ω)
    (hρmem : ∀ h ∈ S, ρ h ∈ κ) (hρsurj : ∀ a ∈ κ, ∃ h ∈ S, ρ h = a)
    (hρadd : ∀ a ∈ S, ∀ b ∈ S, ρ (a + b) = ρ a + ρ b) (hρmul : ∀ a ∈ S, ∀ b ∈ S, ρ (a * b) = ρ a * ρ b)
    (hρalg : ∀ c : k, ρ (algebraMap k E c) = algebraMap k Ω c)
    (hρzero : ∀ h : S, ρ h = 0 ↔ h ∈ maximalIdeal S) :
    ∃ ev : E → Ω,
      (∀ h : strictHenselizationAlongValuation hac htriv S hS hSn, h ∈ maximalIdeal (strictHenselizationAlongValuation hac htriv S hS hSn) ↔ ev h = 0) ∧
      (∀ a ∈ strictHenselizationAlongValuation hac htriv S hS hSn, ∀ b ∈ strictHenselizationAlongValuation hac htriv S hS hSn, ev (a + b) = ev a + ev b) ∧
      (∀ a ∈ strictHenselizationAlongValuation hac htriv S hS hSn, ∀ b ∈ strictHenselizationAlongValuation hac htriv S hS hSn, ev (a * b) = ev a * ev b) ∧
      (∀ c : k, ev (algebraMap k E c) = algebraMap k Ω c) ∧
      (∀ h ∈ strictHenselizationAlongValuation hac htriv S hS hSn, ev h ∈ Local.Derivations.algClosureInCompletion κ) ∧
      (∀ a ∈ Local.Derivations.algClosureInCompletion κ, ∃ h ∈ strictHenselizationAlongValuation hac htriv S hS hSn, ev h = a) ∧
      ∀ h ∈ S, ev h = ρ h := by
  classical
  haveI := hac
  haveI := hSn
  set H := strictHenselizationAlongValuation hac htriv S hS hSn with hHdef
  letI algSH : Algebra S H := (Subalgebra.inclusion (le_strictHenselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS)
    (hSn := hSn))).toRingHom.toAlgebra
  haveI hlocSH : IsLocalHom (algebraMap S H) := (localIndEtale_strictHenselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS)
    (hSn := hSn) hdom).1

  let ρO : S →+* Ω :=
    { toFun := fun s => ρ s
      map_one' := by simpa using hρalg 1
      map_mul' := fun a b => hρmul a a.2 b b.2
      map_zero' := by simpa using hρalg 0
      map_add' := fun a b => hρadd a a.2 b b.2 }
  haveI : IsLocalHom ρO := ⟨fun s hs => by
    have h0 : ρ s ≠ 0 := hs.ne_zero
    have hm : s ∉ maximalIdeal S := fun hm => h0 ((hρzero s).2 hm)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hm
    exact hm⟩
  let ρb : ResidueField S →+* Ω := ResidueField.lift ρO
  have hρb : ∀ s : S, ρb (residue S s) = ρ s := fun s => ResidueField.lift_residue_apply ρO s
  letI : Algebra (ResidueField S) Ω := ρb.toAlgebra

  let j : H →ₐ[S] E := { H.val.toRingHom with commutes' := fun s => rfl }
  haveI hAlg : Algebra.IsAlgebraic (ResidueField S) (ResidueField H) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨h, rfl⟩ := residue_surjective x
    obtain ⟨η, hη, P, Q, hQ, hPQ⟩ := h.2
    have hηH : η ∈ H := localizedAdjoin_le_strictHenselizationAlongValuation hη (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra S η)
    let ηH : H := ⟨η, hηH⟩
    have hja : ∀ p : Polynomial S, ((aeval ηH p : H) : E) = aeval η p := fun p =>
      (Polynomial.aeval_algHom_apply j ηH p).symm
    have hint : IsIntegral S ηH := (isIntegral_algHom_iff j (fun a b hab => Subtype.ext hab)).1 hη.1
    have hres : ∀ p : Polynomial S, residue H (aeval ηH p) ∈ algebraicClosure (ResidueField S) (ResidueField H) := by
      intro p
      have h1 : IsIntegral S (aeval ηH p) :=
        adjoin_le_integralClosure hint (aeval_mem_adjoin_singleton S ηH)
      have h2 : IsIntegral S (residue H (aeval ηH p)) := h1.map (IsScalarTower.toAlgHom S H (ResidueField H))
      exact (mem_algebraicClosure_iff' (F := ResidueField S)).2 h2.tower_top
    have hQ0 : aeval η Q ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hQ
    have hmul : h * aeval ηH Q = aeval ηH P := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, hja, hja, hPQ, div_mul_cancel₀ _ hQ0]
    have hQu : residue H (aeval ηH Q) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, mem_maximalIdeal_strictHenselizationAlongValuation, hja, hQ]
      exact lt_irrefl 1
    have e : residue H h = residue H (aeval ηH P) / residue H (aeval ηH Q) := by
      rw [eq_div_iff hQu, ← _root_.map_mul, hmul]
    rw [← mem_algebraicClosure_iff, e]
    exact div_mem (hres P) (hres Q)
  haveI hACH : IsAlgClosed (ResidueField H) := isAlgClosed_residueField_strictHenselizationAlongValuation
  let ψ : ResidueField H →ₐ[ResidueField S] Ω := IsAlgClosed.lift
  have hψinj : Function.Injective ψ := ψ.toRingHom.injective
  let ev : E → Ω := fun x => if hx : x ∈ H then ψ (residue H ⟨x, hx⟩) else 0
  have hev : ∀ h : H, ev h = ψ (residue H h) := fun h => by simp only [ev, dif_pos h.2]
  have hevS : ∀ s ∈ S, ev s = ρ s := by
    intro s hs
    rw [hev ⟨s, le_strictHenselizationAlongValuation hs⟩]
    have e1 : residue H ⟨s, le_strictHenselizationAlongValuation hs⟩ = algebraMap (ResidueField S) (ResidueField H) (residue S ⟨s, hs⟩) := by
      rw [ResidueField.algebraMap_residue]; rfl
    rw [e1, AlgHom.commutes]
    exact hρb ⟨s, hs⟩

  have hρbκ : ∀ z, ρb z ∈ κ := by
    intro z
    obtain ⟨s, rfl⟩ := residue_surjective z
    rw [hρb]; exact hρmem s s.2
  let σ : ResidueField S →+* κ := ρb.codRestrict κ hρbκ
  have hσ : ∀ z, ((σ z : κ) : Ω) = ρb z := fun z => rfl
  have hσinj : Function.Injective σ := σ.injective
  have hσsurj : Function.Surjective σ := by
    intro a
    obtain ⟨s, hs, hsa⟩ := hρsurj a a.2
    exact ⟨residue S ⟨s, hs⟩, Subtype.ext (by rw [hσ, hρb]; exact hsa)⟩
  have hκσ : (algebraMap κ Ω).comp σ = ρb := RingHom.ext fun z => rfl
  refine ⟨ev, ?_, ?_, ?_, ?_, ?_, ?_, hevS⟩
  · intro h
    rw [hev, _root_.map_eq_zero_iff ψ hψinj, residue_eq_zero_iff]
  · intro a ha b hb
    rw [hev ⟨a + b, add_mem ha hb⟩, hev ⟨a, ha⟩, hev ⟨b, hb⟩, ← _root_.map_add, ← _root_.map_add]; rfl
  · intro a ha b hb
    rw [hev ⟨a * b, mul_mem ha hb⟩, hev ⟨a, ha⟩, hev ⟨b, hb⟩, ← _root_.map_mul, ← _root_.map_mul]; rfl
  · intro c
    rw [hevS _ (S.algebraMap_mem c), hρalg]
  · intro h hh
    rw [hev ⟨h, hh⟩]
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ResidueField S) (residue H ⟨h, hh⟩)
    show ψ (residue H ⟨h, hh⟩) ∈ algebraicClosure κ Ω
    rw [mem_algebraicClosure_iff]
    refine ⟨p.map σ, (Polynomial.map_ne_zero_iff hσinj).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map, hκσ]
    have := congrArg ψ hp
    rw [_root_.map_zero, ← Polynomial.aeval_algHom_apply, aeval_def] at this
    exact this
  · intro a ha
    have ha' : IsAlgebraic κ a := mem_algebraicClosure_iff.1 ha
    obtain ⟨q, hq0, hq⟩ := ha'
    let σe : ResidueField S ≃+* κ := RingEquiv.ofBijective σ ⟨hσinj, hσsurj⟩
    set p := q.map (σe.symm : κ →+* ResidueField S) with hp
    have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff σe.symm.injective).2 hq0
    set pH := p.map (algebraMap (ResidueField S) (ResidueField H)) with hpH
    have hpH0 : pH ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (ResidueField S) (ResidueField H)).injective).2 hp0
    have hcomp : (ψ : ResidueField H →+* Ω).comp (algebraMap (ResidueField S) (ResidueField H)) = ρb :=
      RingHom.ext fun z => ψ.commutes z
    have hcomp2 : ρb.comp (σe.symm : κ →+* ResidueField S) = algebraMap κ Ω := by
      ext z
      show ρb (σe.symm z) = (z : Ω)
      rw [← hσ]
      exact congrArg Subtype.val (σe.apply_symm_apply z)
    have hmap : pH.map (ψ : ResidueField H →+* Ω) = q.map (algebraMap κ Ω) := by
      rw [hpH, hp, Polynomial.map_map, Polynomial.map_map, hcomp, hcomp2]
    have hroots : (pH.map (ψ : ResidueField H →+* Ω)).roots = pH.roots.map (ψ : ResidueField H →+* Ω) :=
      (roots_map_of_injective_of_card_eq_natDegree (f := (ψ : ResidueField H →+* Ω)) hψinj
        IsAlgClosed.card_roots_eq_natDegree).symm
    have haroot : a ∈ (pH.map (ψ : ResidueField H →+* Ω)).roots := by
      rw [hmap, mem_roots ((Polynomial.map_ne_zero_iff (algebraMap κ Ω).injective).2 hq0), IsRoot, eval_map,
        ← aeval_def]
      exact hq
    rw [hroots] at haroot
    obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 haroot
    obtain ⟨h, rfl⟩ := residue_surjective z
    exact ⟨h, h.2, by rw [hev]; exact hz⟩

end Foliation.Curves.LocalToGlobal
