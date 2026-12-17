import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FiberInitialData
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel

lemma aeval_algHom {σ : Type*} {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (x : σ → A) (G : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i => φ (x i)) G = φ (MvPolynomial.aeval x G) :=
  (AlgHom.congr_fun (MvPolynomial.comp_aeval x φ) G).symm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

theorem of_coeff_injective (η : K →ₐ[k] P) (M : IntermediateField k K) {m : ℕ} (Ψ₀ : M →ₐ[k] series m P)
    (Ψ : K →ₐ[k] series m P) (c : Fin m → series m P) (hc : ComparisonInjective c)
    (hΨc : ∀ h, Ψ (M.val h) = subst c (Ψ₀ h))
    (hcontr : ∀ (h : M) I, ‖coeff I (Ψ₀ h)‖ ≤ ‖η h‖) (hconst : ∀ h : K, constantCoeff (Ψ h) = η h)
    (hcc : ∀ h : K, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖) : AffineSemistableModels.ChartCompatibility η Ψ₀ := by
  intro h hh I hI
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1 l).2
  have hbd : IsBounded (Ψ₀ h - C (η h)) := hasBoundedCoeffs_sub ⟨_, hcontr h⟩ (hasBoundedCoeffs_C _)
  obtain ⟨I', hI'⟩ := hc.2 _ hbd I
  have hK : (h : K) ≠ 0 := by simpa using hh
  have hpos : 0 < ‖η h‖ := norm_pos_iff.2 ((map_ne_zero η).2 hK)
  have hsub : subst c (Ψ₀ h - C (η h)) = Ψ (M.val h) - C (η h) := by
    rw [← algebraMap_powerSeries, ← coe_substAlgHom hs, map_sub, AlgHom.commutes, coe_substAlgHom hs,
      ← hΨc]
  rw [hsub, map_sub, map_sub, coeff_C, if_neg hI, sub_zero] at hI'
  by_cases h0' : I' = 0
  · subst h0'
    rw [coeff_C, if_pos rfl, coeff_zero_eq_constantCoeff_apply, hconst] at hI'
    rw [show η (M.val h) = η (h : K) from rfl, sub_self, norm_zero] at hI'
    exact lt_of_le_of_lt hI' hpos
  · rw [coeff_C, if_neg h0', sub_zero] at hI'
    exact lt_of_le_of_lt hI' (hcc _ hK I' h0')

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def FiberDatum {σ : Type} (S : Set (MvPowerSeries σ P)) (x : σ → MvPowerSeries σ P) : Prop :=
  (∀ l, x l ∈ Submodule.span P S ∧ IntegralityCondition (x l)) ∧
    ∀ (G : MvPolynomial σ P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval x G)‖

theorem jacobianData_rename {σ τ : Type} (e : σ ≃ τ) {S : Set (MvPowerSeries τ P)}
    {y : τ → MvPowerSeries τ P} (hy : FiberDatum S y) :
    FiberDatum (rename e.symm '' S) (fun l => rename e.symm (y (e l))) := by
  refine ⟨fun l => ⟨?_, fun I => ?_⟩, fun G I => ?_⟩
  · show _ ∈ Submodule.span P ((rename (R := P) e.symm).toLinearMap '' S)
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem (hy.1 (e l)).1
  · rw [coeff_rename_equiv_symm]; exact (hy.1 (e l)).2 _
  · obtain ⟨I', hI'⟩ := hy.2 (MvPolynomial.rename e G) (Finsupp.mapDomain e I)
    refine ⟨Finsupp.mapDomain e.symm I', ?_⟩
    rw [MvPolynomial.coeff_rename_mapDomain e e.injective] at hI'
    have : MvPolynomial.aeval (fun l => rename e.symm (y (e l))) G =
        rename e.symm (MvPolynomial.aeval y (MvPolynomial.rename e G)) := by
      rw [MvPolynomial.aeval_rename, ← aeval_algHom]; rfl
    rw [this, coeff_rename_equiv_symm, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm,
      Finsupp.mapDomain_id]
    exact hI'

theorem jacobianData_subst {m : ℕ} {S : Set (series m P)} {x : Fin m → series m P} (hx : FiberDatum S x)
    (c : Fin m → series m P) (hc : ComparisonInjective c) : FiberDatum (subst c '' S) (fun l => subst c (x l)) := by
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1 l).2
  refine ⟨fun l => ⟨?_, ?_⟩, fun G I => ?_⟩
  · rw [← coe_substAlgHom hs]
    show _ ∈ Submodule.span P ((substAlgHom (R := P) hs).toLinearMap '' S)
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem (hx.1 l).1
  · exact Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.hasIntegralCoeffs_subst (fun i => Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.order_eq_one_iff.2 (hc.1 i).2)
      (fun i => (hc.1 i).1) (hx.1 l).2
  · have : MvPolynomial.aeval (fun l => subst c (x l)) G = subst c (MvPolynomial.aeval x G) := by
      rw [← coe_substAlgHom hs, aeval_algHom]
    rw [this]
    obtain ⟨I', h1⟩ := hx.2 G I
    obtain ⟨I'', h2⟩ := hc.2 _ (hasBoundedCoeffs_aeval (fun l => ⟨1, (hx.1 l).2⟩) G) I'
    exact ⟨I'', h1.trans h2⟩

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

theorem domain_eq {m : ℕ} {B : IntermediateField k L} {y y' : Fin m → L} {η : L →ₐ[k] P}
    {Ψ Ψg : L →ₐ[k] series m P} (hF : IsFibration B y η Ψ) (hG : IsFibration B y' η Ψg) :
    ∃ τ : Fin m → series m P, (∀ l, IntegralityCondition (τ l) ∧ constantCoeff (τ l) = 0) ∧
      (∀ h, Ψg h = subst τ (Ψ h)) ∧ ∀ (g : series m P) I, ∃ I', ‖coeff I g‖ ≤ ‖coeff I' (subst τ g)‖ := by
  have hctr : ∀ {Ψ₁ : L →ₐ[k] series m P}, IsFibration B y' η Ψ₁ ∨ IsFibration B y η Ψ₁ →
      IsContraction B ((AlgHom.id k P).comp η) Ψ₁ := by
    intro Ψ₁ h
    rw [AlgHom.id_comp]
    rcases h with h | h
    · exact h.ctr
    · exact h.ctr
  obtain ⟨τ, hτ, heq⟩ := hF.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψg (hctr (Or.inl hG))
  obtain ⟨τ', hτ', heq'⟩ := hG.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ (hctr (Or.inr hF))
  have e1 : ∀ h, Ψg h = subst τ (Ψ h) := fun h => by simpa [map_id] using heq h
  have e2 : ∀ h, Ψ h = subst τ' (Ψg h) := fun h => by simpa [map_id] using heq' h
  have hs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  have hs' : HasSubst τ' := hasSubst_of_constantCoeff_zero fun l => (hτ' l).2
  set ρ : Fin m → series m P := fun s => subst τ' (τ s)
  have hρ0 : ∀ s, constantCoeff (ρ s) = 0 := fun s =>
    constantCoeff_subst_eq_zero hs' (fun l => (hτ' l).2) (hτ s).2
  have hfixΨ : ∀ h, subst ρ (Ψ h) = Ψ h := fun h => by
    rw [← subst_comp_subst_apply hs hs', ← e1, ← e2]
  set E : Fin m → series m P := fun a => Ψ (y a) - C (η (y a))
  have hE0 : ∀ a, constantCoeff (E a) = 0 := fun a => by
    simp [E, hF.ctr.const]
  have hsρ : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  have hfix : ∀ a, subst ρ (E a) = E a := fun a => by
    simp only [E]
    rw [← algebraMap_powerSeries, ← coe_substAlgHom hsρ, map_sub, AlgHom.commutes, coe_substAlgHom hsρ,
      hfixΨ]
  have hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (E a)).det ≠ 0 := by
    have h := hF.et
    unfold linearPart at h
    convert h using 3
    ext a b
    simp [E, coeff_C]
  have hρX := eq_X_of_apply_eq_self E hE0 hdet ρ hρ0 hfix
  have hid : ∀ g, subst τ' (subst τ g) = g := fun g => by
    rw [subst_comp_subst_apply hs hs']
    have : ρ = fun s => (X s : series m P) := funext hρX
    show subst ρ g = g
    rw [this]
    exact congrFun subst_self g
  refine ⟨τ, hτ, e1, fun g I => ?_⟩
  obtain ⟨I', hI'⟩ := exists_coeff_subst_le (fun l => (hτ' l).2) (fun l => (hτ' l).1) (subst τ g) I
  exact ⟨I', by rwa [hid] at hI'⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel
