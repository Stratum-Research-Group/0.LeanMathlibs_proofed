import Foliation.AllRanks.Global.InvariantIdeals.EtaleLogDerivationSpanEquality

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Compat.Torification TensorProduct
open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem restrictDerivationSubalgebra_mem_foliationLogDerivations (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    (P : Set E) (θ : Derivation k E E) (hθ : θ ∈ foliationLogDerivationExtensions K F C P) (hC : ∀ c ∈ C, θ c ∈ C) :
    restrictDerivationSubalgebra C θ hC ∈ foliationLogDerivations K F C P := by
  obtain ⟨hF, -, hP⟩ := (mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ
  exact ⟨⟨θ, hF, fun s => rfl⟩, fun x hx => hP x x.2 hx⟩

theorem fractionFieldIn_le_of_le {C D : Subalgebra k E} (h : C ≤ D) : fractionFieldIn C ≤ fractionFieldIn D :=
  IntermediateField.adjoin_le_iff.2 (fun x hx => mem_fractionFieldIn_of_mem D (h hx))

theorem foliationLogDerivations_etale_free_projective [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C C' : Subalgebra k E) (P : Set E) (hC : C.FG)
    (hKC : K ≤ fractionFieldIn C) (hP : P ⊆ C) (hCC' : IsEtaleOver C C') :
    (∀ r : ℕ, Module.Free C (foliationLogDerivations K F C P) ∧ Module.Finite C (foliationLogDerivations K F C P) ∧
        Module.finrank C (foliationLogDerivations K F C P) = r →
      Module.Free C' (foliationLogDerivations K F C' P) ∧ Module.Finite C' (foliationLogDerivations K F C' P) ∧
        Module.finrank C' (foliationLogDerivations K F C' P) = r) ∧
    (Module.Projective C (foliationLogDerivations K F C P) ∧ Module.Finite C (foliationLogDerivations K F C P) →
      Module.Projective C' (foliationLogDerivations K F C' P) ∧ Module.Finite C' (foliationLogDerivations K F C' P)) := by
  classical
  have hstep := foliationLogDerivationExtensions_etale_eq_span K hK F C C' P hC hKC hP hCC'
  obtain ⟨h, he⟩ := hCC'
  letI : Algebra C C' := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.Etale C C' := he
  haveI : Module.Flat C C' := inferInstance
  have hKC' : K ≤ fractionFieldIn C' := hKC.trans (fractionFieldIn_le_of_le h)
  set T := foliationLogDerivations K F C P with hT
  set T' := foliationLogDerivations K F C' P with hT'
  letI : Module C T' := Module.compHom T' (algebraMap C C')
  haveI : IsScalarTower C C' T' := ⟨fun c c' t => by
    show (c • c') • t = algebraMap C C' c • (c' • t)
    rw [_root_.Algebra.smul_def, mul_smul]⟩

  choose θE hθE hθEv using fun δ : T => (tsharp_existsUnique_ext K hK F C P hKC δ.1 δ.2).exists
  have hθE_add : ∀ a b : T, θE (a + b) = θE a + θE b := by
    intro a b
    apply derivation_ext_of_agree_on_chart K hK C hKC
    intro c hc
    rw [Derivation.add_apply, hθEv (a + b) ⟨c, hc⟩, hθEv a ⟨c, hc⟩, hθEv b ⟨c, hc⟩]
    rfl
  have hθE_smul : ∀ (r : C) (a : T), θE (r • a) = (r : E) • θE a := by
    intro r a
    apply derivation_ext_of_agree_on_chart K hK C hKC
    intro c hc
    rw [Derivation.smul_apply, hθEv (r • a) ⟨c, hc⟩, hθEv a ⟨c, hc⟩, smul_eq_mul]
    rfl
  have hup : ∀ a : T, θE a ∈ foliationLogDerivationExtensions K F C' P := fun a => foliationLogDerivationExtensions_subset_of_isEtaleOver K F C C' P hP ⟨h, he⟩ _ (hθE a)
  have hpres : ∀ a : T, ∀ c ∈ C', θE a c ∈ C' := fun a => ((mem_foliationLogDerivationExtensions_iff K F C' P _).1 (hup a)).2.1
  let ρ : T → T' := fun a => ⟨restrictDerivationSubalgebra C' (θE a) (hpres a), restrictDerivationSubalgebra_mem_foliationLogDerivations K F C' P _ (hup a) (hpres a)⟩
  have hρ : ∀ a (y : C'), (((ρ a).1 y : C') : E) = θE a y := fun a y => rfl
  let f : T →ₗ[C] T' :=
    { toFun := ρ
      map_add' := fun a b => by
        apply Subtype.ext; ext y
        show θE (a + b) y = ((((ρ a + ρ b : T') : Derivation k C' C') y : C') : E)
        rw [hθE_add]; rfl
      map_smul' := fun r a => by
        apply Subtype.ext; ext y
        show θE (r • a) y = ((((algebraMap C C' r • ρ a : T') : Derivation k C' C') y : C') : E)
        rw [hθE_smul]; rfl }
  let Φ : C' ⊗[C] T →ₗ[C'] T' := f.liftBaseChange C'
  have hΦ : ∀ (c' : C') (a : T), Φ (c' ⊗ₜ a) = c' • ρ a := fun c' a => by
    simp [Φ, LinearMap.liftBaseChange_tmul, f]

  obtain ⟨s, hs⟩ := hC
  let x : s → E := fun i => (i : E)
  have hx : Algebra.adjoin k (Set.range x) = C := by
    have : Set.range x = (↑s : Set E) := by ext z; simp [x]
    rw [this, hs]
  have hxC : ∀ i, x i ∈ C := fun i => by rw [← hs]; exact Algebra.subset_adjoin i.2
  let vecC : T →ₗ[C] (s → C) :=
    { toFun := fun a j => a.1 ⟨x j, hxC j⟩
      map_add' := fun a b => by ext j; rfl
      map_smul' := fun r a => by ext j; rfl }
  have hvecC : Function.Injective vecC := by
    intro a b hab
    have e : θE a = θE b := by
      apply derivation_eq_of_eq_on_generators K hK C hKC x hx
      intro j
      have := congrArg (fun v : s → C => ((v j : C) : E)) hab
      rw [hθEv a ⟨x j, hxC j⟩, hθEv b ⟨x j, hxC j⟩]
      exact this
    apply Subtype.ext; ext c
    rw [← hθEv a c, ← hθEv b c, e]
  let vec' : T' → (s → E) := fun t j => ((t.1 ⟨x j, h (hxC j)⟩ : C') : E)
  let χ : C' ⊗[C] T →ₗ[C] (s → C') :=
    (Algebra.TensorProduct.piScalarRight C C C' s).toLinearMap ∘ₗ vecC.lTensor C'
  have hχ : Function.Injective χ :=
    (Algebra.TensorProduct.piScalarRight C C C' s).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap vecC hvecC)
  have hcomp : ∀ z : C' ⊗[C] T, vec' (Φ z) = fun j => ((χ z j : C') : E) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => ext j; simp [vec', χ]
    | tmul c' a =>
      ext j
      rw [hΦ]
      simp only [vec', χ, LinearMap.comp_apply, LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply,
        Algebra.TensorProduct.piScalarRight_tmul]
      show (c' : E) * θE a (x j) = (((a.1 ⟨x j, hxC j⟩ : C) • c' : C') : E)
      rw [_root_.Algebra.smul_def, hθEv a ⟨x j, hxC j⟩]
      show (c' : E) * ((a.1 ⟨x j, hxC j⟩ : C) : E) = ((a.1 ⟨x j, hxC j⟩ : C) : E) * (c' : E)
      ring
    | add z w hz hw =>
      ext j
      have e1 := congrArg (fun v => v j) hz
      have e2 := congrArg (fun v => v j) hw
      simp only [vec'] at e1 e2 ⊢
      rw [map_add, map_add]
      show ((((Φ z + Φ w : T') : Derivation k C' C') ⟨x j, h (hxC j)⟩ : C') : E) = _
      rw [Submodule.coe_add, Derivation.add_apply, Subalgebra.coe_add, e1, e2, Pi.add_apply, Subalgebra.coe_add]
  have hevalsum : ∀ (y : C') {ι' : Type} (s : Finset ι') (g : ι' → T'),
      ((((∑ i ∈ s, g i : T') : Derivation k C' C') y : C') : E) = ∑ i ∈ s, ((((g i : T') : Derivation k C' C') y : C') : E) := by
    intro y ι' s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hinj : Function.Injective Φ := by
    intro z w hzw
    apply hχ
    funext j
    apply Subtype.ext
    have := congrArg (fun v => v j) ((hcomp z).symm.trans ((congrArg vec' hzw).trans (hcomp w)))
    exact this
  have hsurj : Function.Surjective Φ := by
    intro t
    obtain ⟨θ, hθ, hθv⟩ := (tsharp_existsUnique_ext K hK F C' P hKC' t.1 t.2).exists
    rw [hstep] at hθ
    obtain ⟨n, c, δ, hc, hδ, hθeq⟩ := hθ
    have hδC : ∀ i, ∀ y ∈ C, δ i y ∈ C := fun i => ((mem_foliationLogDerivationExtensions_iff K F C P _).1 (hδ i)).2.1
    let d : Fin n → T := fun i => ⟨restrictDerivationSubalgebra C (δ i) (hδC i), restrictDerivationSubalgebra_mem_foliationLogDerivations K F C P _ (hδ i) (hδC i)⟩
    have hd : ∀ i, θE (d i) = δ i := by
      intro i
      apply derivation_ext_of_agree_on_chart K hK C hKC
      intro y hy
      rw [hθEv (d i) ⟨y, hy⟩]; rfl
    refine ⟨∑ i, (⟨c i, hc i⟩ : C') ⊗ₜ d i, ?_⟩
    rw [map_sum]
    apply Subtype.ext; ext y
    rw [hevalsum, ← hθv y, hθeq, derivation_finsetSum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hΦ]
    show (c i : E) * θE (d i) y = (c i • δ i) y
    rw [hd, Derivation.smul_apply, smul_eq_mul]
  let e : (C' ⊗[C] T) ≃ₗ[C'] T' := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  refine ⟨fun r ⟨hfree, hfin, hrank⟩ => ?_, fun ⟨hproj, hfin⟩ => ?_⟩
  · haveI := hfree; haveI := hfin
    refine ⟨Module.Free.of_equiv e, Module.Finite.equiv e, ?_⟩
    rw [← e.finrank_eq, Module.finrank_baseChange, hrank]
  · haveI := hproj; haveI := hfin
    exact ⟨Module.Projective.of_equiv e, Module.Finite.equiv e⟩

theorem logDerivationsEtaleBaseChange : LogDerivationsEtaleBaseChange.{u} := by
  intro k E _ _ _ _ _ _ K hK F C C' P hC hKC hP hCC'
  exact ⟨foliationLogDerivationExtensions_etale_eq_span K hK F C C' P hC hKC hP hCC', foliationLogDerivations_etale_free_projective K hK F C C' P hC hKC hP hCC'⟩

end Foliation.AllRanks.Global.InvariantIdeals
