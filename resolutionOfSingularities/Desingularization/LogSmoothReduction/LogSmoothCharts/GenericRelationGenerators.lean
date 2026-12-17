import Mathlib

open Polynomial

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_gen_up_to {D : Type u} [CommRing D] [IsDomain D] (𝔮 : Ideal D[X]) (h𝔮 : 𝔮 ≠ ⊥) :
    ∃ f ∈ 𝔮, ∀ a ∈ 𝔮, ∃ δ : D, δ ≠ 0 ∧ C δ * a ∈ Ideal.span {f} := by
  classical
  have hex : ∃ d, ∃ f ∈ 𝔮, f ≠ 0 ∧ f.natDegree = d := by
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔮
    exact ⟨_, f, hf, hf0, rfl⟩
  obtain ⟨f, hf, hf0, hfd⟩ := Nat.find_spec hex
  refine ⟨f, hf, fun a ha => ?_⟩
  induction hn : a.natDegree using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases ha0 : a = 0
    · exact ⟨1, one_ne_zero, by simp [ha0]⟩
    have hle : f.natDegree ≤ a.natDegree := by
      rw [hfd]; exact Nat.find_min' hex ⟨a, ha, ha0, rfl⟩
    have hlf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
    have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 ha0
    set k := a.natDegree - f.natDegree with hk
    set a' := C f.leadingCoeff * a - C a.leadingCoeff * X ^ k * f with ha'
    have ha'm : a' ∈ 𝔮 := 𝔮.sub_mem (𝔮.mul_mem_left _ ha) (𝔮.mul_mem_left _ hf)
    have hfm : f ∈ Ideal.span {f} := Ideal.subset_span rfl
    by_cases ha'0 : a' = 0
    · refine ⟨f.leadingCoeff, hlf, ?_⟩
      have : C f.leadingCoeff * a = C a.leadingCoeff * X ^ k * f := sub_eq_zero.1 ha'0
      rw [this]; exact Ideal.mul_mem_left _ _ hfm
    have hd1 : (C f.leadingCoeff * a).degree = (a.natDegree : WithBot ℕ) := by
      rw [degree_C_mul hlf, degree_eq_natDegree ha0]
    have hd2 : (C a.leadingCoeff * X ^ k * f).degree = (a.natDegree : WithBot ℕ) := by
      rw [degree_mul, degree_C_mul_X_pow k hla, degree_eq_natDegree hf0, ← Nat.cast_add, hk,
        Nat.sub_add_cancel hle]
    have hlc : (C f.leadingCoeff * a).leadingCoeff = (C a.leadingCoeff * X ^ k * f).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C, leadingCoeff_X_pow,
        mul_one, mul_comm]
    have hlt := degree_sub_lt_left (hd1.trans hd2.symm) (mul_ne_zero (C_ne_zero.2 hlf) ha0) hlc
    have hlt' : a'.natDegree < n := by
      rw [← hn]
      have := natDegree_lt_natDegree ha'0 hlt
      rwa [natDegree_C_mul hlf] at this
    obtain ⟨δ, hδ, hm⟩ := ih _ hlt' a' ha'm rfl
    refine ⟨δ * f.leadingCoeff, mul_ne_zero hδ hlf, ?_⟩
    have : C (δ * f.leadingCoeff) * a = C δ * a' + C δ * (C a.leadingCoeff * X ^ k) * f := by
      rw [ha']; simp only [map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ hm (Ideal.mul_mem_left _ _ hfm)

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.HasGenericRelationGenerators (σ : Type) [Fintype σ] : Prop :=
  ∀ (D : Type u) [CommRing D] [IsDomain D] (𝔭 : Ideal (MvPolynomial σ D)), 𝔭.IsPrime →
    (∀ a : D, MvPolynomial.C a ∈ 𝔭 → a = 0) →
    (∀ i : σ, ∃ P : D[X], P ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) P ∈ 𝔭) →
    ∃ g : σ → MvPolynomial σ D, (∀ i, g i ∈ 𝔭) ∧ ∀ f ∈ 𝔭, ∃ h ∉ 𝔭, h * f ∈ Ideal.span (Set.range g)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algEquiv_apply_aeval {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (x : A) (P : R[X]) : e (Polynomial.aeval x P) = Polynomial.aeval (e x) P :=
  (Polynomial.aeval_algHom_apply e.toAlgHom x P).symm

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.hasGenericRelationGenerators_pEmpty : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.HasGenericRelationGenerators.{u} PEmpty := by
  intro D _ _ 𝔭 hp h0 _
  refine ⟨fun i => i.elim, fun i => i.elim, fun f hf => ⟨1, hp.ne_top ∘ (Ideal.eq_top_iff_one _).2, ?_⟩⟩
  have hf' : f = MvPolynomial.C (MvPolynomial.isEmptyAlgEquiv D PEmpty f) := by
    conv_lhs => rw [← (MvPolynomial.isEmptyAlgEquiv D PEmpty).symm_apply_apply f]
    rfl
  have h := h0 (MvPolynomial.isEmptyAlgEquiv D PEmpty f) (by rw [← hf']; exact hf)
  rw [hf', h]
  simp

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.hasGenericRelationGenerators_of_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (h : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.HasGenericRelationGenerators.{u} α) : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.HasGenericRelationGenerators.{u} β := by
  intro D _ _ 𝔭 hp h0 halg
  set E : MvPolynomial α D ≃ₐ[D] MvPolynomial β D := MvPolynomial.renameEquiv D e with hE
  have hEX : ∀ i, E (MvPolynomial.X i) = MvPolynomial.X (e i) := fun i => by simp [hE]
  have hEC : ∀ a, E (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [hE]
  set 𝔭α : Ideal (MvPolynomial α D) := 𝔭.comap E with h𝔭α
  have hpα : 𝔭α.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hg, hgen⟩ := h D 𝔭α hpα (fun a ha => h0 a (by rw [h𝔭α, Ideal.mem_comap, hEC] at ha; exact ha)) (fun i => by
    obtain ⟨P, hP, hPm⟩ := halg (e i)
    refine ⟨P, hP, ?_⟩
    rw [h𝔭α, Ideal.mem_comap, ← Polynomial.aeval_algHom_apply]
    simpa [hEX] using hPm)
  refine ⟨fun j => E (g (e.symm j)), fun j => hg _, fun f hf => ?_⟩
  obtain ⟨k, hk, hkm⟩ := hgen (E.symm f) (by simpa [h𝔭α] using hf)
  refine ⟨E k, hk, ?_⟩
  have := Ideal.mem_map_of_mem (E : MvPolynomial α D →+* MvPolynomial β D) hkm
  rw [Ideal.map_span, map_mul] at this
  simp only [RingHom.coe_coe, AlgEquiv.apply_symm_apply] at this
  convert this using 2
  ext x
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨g (e.symm j), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨e i, by simp⟩

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.hasGenericRelationGenerators_option {α : Type} [Fintype α] (h : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.HasGenericRelationGenerators.{u} α) : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.HasGenericRelationGenerators.{u} (Option α) := by
  intro D _ _ 𝔭 hp h0 halg
  classical
  set e : MvPolynomial (Option α) D ≃ₐ[D] MvPolynomial α D[X] := MvPolynomial.optionEquivRight D α with he
  set 𝔭' : Ideal (MvPolynomial α D[X]) := 𝔭.comap e.symm with h𝔭'
  have hp' : 𝔭'.IsPrime := Ideal.comap_isPrime _ _
  have hm' : ∀ x, x ∈ 𝔭' ↔ e.symm x ∈ 𝔭 := fun x => Iff.rfl
  set 𝔭₁ : Ideal D[X] := 𝔭'.comap (MvPolynomial.C : D[X] →+* MvPolynomial α D[X]) with h𝔭₁
  have hp₁ : 𝔭₁.IsPrime := Ideal.comap_isPrime _ _
  have heC : ∀ a : D, e.symm (MvPolynomial.C (Polynomial.C a)) = MvPolynomial.C a := fun a => by
    rw [AlgEquiv.symm_apply_eq, he, MvPolynomial.optionEquivRight_C]

  have hι : ∀ a : D, Polynomial.C a ∈ 𝔭₁ → a = 0 := fun a ha => h0 a (by
    rw [h𝔭₁, Ideal.mem_comap, hm', heC] at ha; exact ha)
  let D' := D[X] ⧸ 𝔭₁
  let ι : D →+* D' := (Ideal.Quotient.mk 𝔭₁).comp Polynomial.C
  have hιi : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hι a (Ideal.Quotient.eq_zero_iff_mem.1 ha)
  set μ : MvPolynomial α D[X] →+* MvPolynomial α D' := MvPolynomial.map (Ideal.Quotient.mk 𝔭₁) with hμ
  have hμs : Function.Surjective μ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker μ ≤ 𝔭' := by
    rw [hμ, MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_le_iff_le_comap]
  set 𝔭'' := 𝔭'.map μ with h𝔭''
  have hp'' : 𝔭''.IsPrime := Ideal.map_isPrime_of_surjective hμs hker
  have hcm : ∀ x, μ x ∈ 𝔭'' ↔ x ∈ 𝔭' := fun x => by
    rw [← Ideal.mem_comap, h𝔭'', Ideal.comap_map_of_surjective _ hμs, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker]

  obtain ⟨g'', hg'', hgen''⟩ := h D' 𝔭'' hp'' (fun a' ha' => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a'
    rw [show (MvPolynomial.C (Ideal.Quotient.mk 𝔭₁ b) : MvPolynomial α D') = μ (MvPolynomial.C b) by
      rw [hμ, MvPolynomial.map_C], hcm] at ha'
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha') (fun i => by
    obtain ⟨P, hP, hPm⟩ := halg (some i)
    refine ⟨P.map ι, (Polynomial.map_ne_zero_iff hιi).2 hP, ?_⟩
    have h1 : e (Polynomial.aeval (MvPolynomial.X (some i)) P) ∈ 𝔭' := by
      rw [hm', AlgEquiv.symm_apply_apply]; exact hPm
    have h2 := Ideal.mem_map_of_mem μ h1
    convert h2 using 1
    rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algEquiv_apply_aeval, he, MvPolynomial.optionEquivRight_X_some, Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.hom_eval₂, Polynomial.eval₂_map, hμ, MvPolynomial.map_X]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, ι, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.map_C])

  have h𝔭₁0 : 𝔭₁ ≠ ⊥ := by
    obtain ⟨P, hP, hPm⟩ := halg none
    intro hb
    apply hP
    have : P ∈ 𝔭₁ := by
      rw [h𝔭₁, Ideal.mem_comap, hm']
      convert hPm using 1
      rw [AlgEquiv.symm_apply_eq, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algEquiv_apply_aeval, he,
        MvPolynomial.optionEquivRight_X_none, ← MvPolynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply,
        Polynomial.aeval_X_left_apply]
    rw [hb] at this
    exact (Submodule.mem_bot _).1 this
  obtain ⟨f₁, hf₁, hf₁g⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_gen_up_to 𝔭₁ h𝔭₁0
  have hker' : ∀ z ∈ RingHom.ker μ, ∃ δ : D, δ ≠ 0 ∧
      MvPolynomial.C (Polynomial.C δ) * z ∈ Ideal.span {(MvPolynomial.C f₁ : MvPolynomial α D[X])} := by
    intro z hz
    rw [hμ, MvPolynomial.ker_map, Ideal.mk_ker] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨δ, hδ, hm⟩ := hf₁g a ha
      refine ⟨δ, hδ, ?_⟩
      have := Ideal.mem_map_of_mem (MvPolynomial.C : D[X] →+* MvPolynomial α D[X]) hm
      rwa [Ideal.map_span, Set.image_singleton, map_mul] at this
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨δ₁, hδ₁, h₁⟩ := hx
      obtain ⟨δ₂, hδ₂, h₂⟩ := hy
      refine ⟨δ₁ * δ₂, mul_ne_zero hδ₁ hδ₂, ?_⟩
      have : MvPolynomial.C (Polynomial.C (δ₁ * δ₂)) * (x + y) =
          MvPolynomial.C (Polynomial.C δ₂) * (MvPolynomial.C (Polynomial.C δ₁) * x) +
            MvPolynomial.C (Polynomial.C δ₁) * (MvPolynomial.C (Polynomial.C δ₂) * y) := by
        simp only [map_mul]; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₁) (Ideal.mul_mem_left _ _ h₂)
    | smul r x _ hx =>
      obtain ⟨δ, hδ, h₁⟩ := hx
      refine ⟨δ, hδ, ?_⟩
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ _ h₁

  choose g' hg' using fun i => hμs (g'' i)
  let G : Option α → MvPolynomial α D[X] := fun o => Option.elim o (MvPolynomial.C f₁) g'
  have hG : ∀ o, G o ∈ 𝔭' := by
    rintro (_ | i)
    · exact hf₁
    · show g' i ∈ 𝔭'
      rw [← hcm, hg']; exact hg'' i
  have hGgen : ∀ x ∈ 𝔭', ∃ k ∉ 𝔭', k * x ∈ Ideal.span (Set.range G) := by
    intro x hx
    obtain ⟨k'', hk'', hkm''⟩ := hgen'' (μ x) ((hcm x).2 hx)
    obtain ⟨k', rfl⟩ := hμs k''
    have hspan : Ideal.span (Set.range g'') = (Ideal.span (Set.range g')).map μ := by
      have : g'' = μ ∘ g' := funext fun i => (hg' i).symm
      rw [Ideal.map_span, ← Set.range_comp, this]
    rw [hspan, ← map_mul, Ideal.mem_map_iff_of_surjective _ hμs] at hkm''
    obtain ⟨y, hy, hyx⟩ := hkm''
    obtain ⟨δ, hδ, hδm⟩ := hker' (k' * x - y) (by rw [RingHom.mem_ker, map_sub, hyx, sub_self])
    refine ⟨MvPolynomial.C (Polynomial.C δ) * k', fun hmem => ?_, ?_⟩
    · rcases hp'.mem_or_mem hmem with h1 | h1
      · exact hδ (hι δ h1)
      · exact hk'' ((hcm k').2 h1)
    · have : MvPolynomial.C (Polynomial.C δ) * k' * x =
          MvPolynomial.C (Polynomial.C δ) * (k' * x - y) + MvPolynomial.C (Polynomial.C δ) * y := by ring
      rw [this]
      refine Ideal.add_mem _ ((Ideal.span_mono ?_) hδm) (Ideal.mul_mem_left _ _ ((Ideal.span_mono ?_) hy))
      · rintro _ rfl; exact ⟨none, rfl⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨some i, rfl⟩

  refine ⟨fun o => e.symm (G o), fun o => (hm' _).1 (hG o), fun f hf => ?_⟩
  obtain ⟨k, hk, hkm⟩ := hGgen (e f) (by rw [hm', AlgEquiv.symm_apply_apply]; exact hf)
  refine ⟨e.symm k, fun h' => hk ((hm' k).2 h'), ?_⟩
  have := Ideal.mem_map_of_mem (e.symm : MvPolynomial α D[X] →+* MvPolynomial (Option α) D) hkm
  rw [Ideal.map_span, map_mul] at this
  simp only [RingHom.coe_coe, AlgEquiv.symm_apply_apply] at this
  convert this using 2
  rw [← Set.range_comp]
  rfl

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.hasGenericRelationGenerators (σ : Type) [Fintype σ] : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.HasGenericRelationGenerators.{u} σ := by
  refine Fintype.induction_empty_option (P := fun σ _ => Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.HasGenericRelationGenerators.{u} σ) (fun α β _ e h => ?_) Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.hasGenericRelationGenerators_pEmpty
    (fun α _ h => Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.hasGenericRelationGenerators_option h) σ
  let _ : Fintype α := Fintype.ofEquiv β e.symm
  exact Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.hasGenericRelationGenerators_of_equiv e h

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
