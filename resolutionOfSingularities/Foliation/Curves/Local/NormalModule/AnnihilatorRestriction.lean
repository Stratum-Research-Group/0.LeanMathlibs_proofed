import Foliation.Curves.Local.NormalModule.ExtensionOfBoundedDerivation

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

variable (S : DenseBlockData F)

def restrictToLJ (hle : S.towerTopField ≤ algClosureInCompletion K) (x : Derivation k (algClosureInCompletion K) Ω) : Derivation k S.towerTopField Ω :=
  Derivation.mk'
    { toFun := fun a => x ⟨a, hle a.2⟩
      map_add' := fun a b => by
        have : (⟨((a + b : S.towerTopField) : Ω), hle (a + b).2⟩ : algClosureInCompletion K) = ⟨a, hle a.2⟩ + ⟨b, hle b.2⟩ := rfl
        rw [this, map_add]
      map_smul' := fun c a => by
        have : (⟨((c • a : S.towerTopField) : Ω), hle (c • a).2⟩ : algClosureInCompletion K) = c • ⟨a, hle a.2⟩ := rfl
        rw [this, x.map_smul]; rfl }
    (fun a b => by
      have : (⟨((a * b : S.towerTopField) : Ω), hle (a * b).2⟩ : algClosureInCompletion K) = ⟨a, hle a.2⟩ * ⟨b, hle b.2⟩ := rfl
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [this, Derivation.leibniz]
      simp [Algebra.smul_def, smul_eq_mul])

theorem restrictToLJ_apply (hle : S.towerTopField ≤ algClosureInCompletion K) (x : Derivation k (algClosureInCompletion K) Ω) (a : S.towerTopField) :
    restrictToLJ S hle x a = x ⟨a, hle a.2⟩ := rfl

theorem eq_of_mem_boundedDerivations_of_eqOn_towerTopField (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) {θ θ' : Derivation k Ω Ω}
    (hθ : θ ∈ boundedDerivations k Ω) (hθ' : θ' ∈ boundedDerivations k Ω) (h : ∀ a : S.towerTopField, θ a = θ' a) : θ = θ' := by
  obtain ⟨θ0, -, hu⟩ := (hC15.2.2.1 S.tower hstd.tower_maxThick).1 (θ'.compAlgebraMap S.towerTopField)
  have e1 := hu θ ⟨hθ, fun a => by rw [h a]; rfl⟩
  have e2 := hu θ' ⟨hθ', fun a => rfl⟩
  rw [e1, e2]

theorem derivationRestrictKa_injOn_boundedDerivations_and_isCompl_Wz (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) :
    (∀ θ ∈ boundedDerivations k Ω, derivationRestrictKa K θ = 0 → θ = 0) ∧ IsCompl (boundedDerivationsRestricted K) S.relativeDerivations := by
  have hle := towerTopField_le_Ka_of_isStandard S hstd hB
  have hkill : ∀ θ ∈ boundedDerivations k Ω, (∀ a : S.towerTopField, θ a = 0) → θ = 0 := fun θ hθ h =>
    eq_of_mem_boundedDerivations_of_eqOn_towerTopField S hstd hC15 hθ (zero_mem _) (fun a => by rw [h a]; rfl)
  refine ⟨fun θ hθ h0 => hkill θ hθ (fun a => ?_), ?_⟩
  · have := congrArg (fun x : Derivation k (algClosureInCompletion K) Ω => x ⟨a, hle a.2⟩) h0
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨θ, hθ, rfl⟩ hW
    have : θ = 0 := hkill θ hθ (fun a => by simpa using hW ⟨a, hle a.2⟩ a.2)
    rw [this, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨θ, hθ, -⟩ := (hC15.2.2.1 S.tower hstd.tower_maxThick).1 (restrictToLJ S hle x)
    rw [Submodule.mem_sup]
    refine ⟨derivationRestrictKa K θ, ⟨θ, hθ.1, rfl⟩, x - derivationRestrictKa K θ, fun a ha => ?_, by abel⟩
    have := hθ.2 ⟨a, ha⟩
    rw [restrictToLJ_apply] at this
    simp only [Derivation.sub_apply, derivationRestrictKa_apply]
    rw [this, sub_self]

theorem baseWithTower_le_towerTopField_of_isStandard (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) : S.baseWithTower ≤ S.towerTopField := by
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := (hB.2.2.2.1 S.tower hstd.tower_maxThick.1 0 S.tower.numBlocks (Nat.zero_le _)).1
  have hfr := hstd.standard.2
  unfold DenseBlockData.baseWithTower
  rw [IntermediateField.adjoin_le_iff]
  rintro w ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · apply hL0
    rw [← hfr.valuePow_valueCoord i]
    refine hB.1 _ (Submodule.subset_span ⟨F.valueCoord i, ⟨hfr.valueCoord_mem i, hfr.valueCoord_ne_zero i⟩, rfl⟩)
  · apply hL0; apply hB.2.1
    refine mem_algebraicClosure_iff.mpr ?_
    exact isAlgebraic_algebraMap (R := IntermediateField.adjoin k (Set.range F.residueCoord)) (A := Ω)
      ⟨F.residueCoord j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  · obtain ⟨j, t⟩ := p
    have h1 : S.tower.stageField F (j.val + 1) ≤ S.towerTopField :=
      (hB.2.2.2.1 S.tower hstd.tower_maxThick.1 (j.val + 1) S.tower.numBlocks j.isLt).1
    apply h1
    have h2 : S.tower.stageField F (j.val + 1) = relAlgClosureAdjoin (S.tower.stageField F j) (Set.range (S.tower.generator j)) := by
      show (if h : j.val < S.tower.numBlocks then relAlgClosureAdjoin (S.tower.stageField F j) (Set.range (S.tower.generator ⟨j.val, h⟩)) else _) = _
      rw [dif_pos j.isLt]
    rw [h2]
    refine mem_algebraicClosure_iff.mpr ?_
    exact isAlgebraic_algebraMap (R := IntermediateField.adjoin k ((S.tower.stageField F j : Set Ω) ∪ Set.range (S.tower.generator j)))
      (A := Ω) ⟨S.tower.elemAt ⟨j, t⟩, IntermediateField.subset_adjoin k _ (Or.inr ⟨t, rfl⟩)⟩

theorem isAlgebraic_adjoin_towerTopField_z (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (a : algClosureInCompletion K) :
    IsAlgebraic (IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)) (a : Ω) := by
  set E := IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)
  have hK : K ≤ (algebraicClosure E Ω).restrictScalars k := by
    intro x hx
    have h1 : IsAlgebraic ((IntermediateField.adjoin S.baseWithTower (Set.range S.denseBlock)).restrictScalars k) x :=
      hstd.isAlgebraic_adjoin_denseBlock x hx
    rw [IntermediateField.restrictScalars_adjoin] at h1
    have h2 : IntermediateField.adjoin k ((S.baseWithTower : Set Ω) ∪ Set.range S.denseBlock) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | hw)
      · exact IntermediateField.subset_adjoin k _ (Or.inl (baseWithTower_le_towerTopField_of_isStandard S hstd hB hw))
      · exact IntermediateField.subset_adjoin k _ (Or.inr hw)
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_of_le_intermediateField h2 h1)
  have h3 : IsAlgebraic (algebraicClosure E Ω) (a : Ω) := isAlgebraic_of_le_intermediateField hK (isAlgebraic_Ka a)
  exact IsAlgebraic.restrictScalars E h3

def zKa (hstd : S.IsStandard) (l : Fin S.trdeg) : algClosureInCompletion K := ⟨S.denseBlock l, intermediateField_le_Ka (hstd.denseBlock_mem_field l)⟩

theorem dz_spec (hdz : S.PartialDenseExists) (q : Fin S.trdeg) :
    (∀ a : S.towerTopField, derivationToFun (S.partialDense q) a = 0) ∧ ∀ l, derivationToFun (S.partialDense q) (S.denseBlock l) = if l = q then 1 else 0 := by
  unfold DenseBlockData.partialDense; rw [dif_pos (hdz q)]; exact (hdz q).choose_spec

theorem partialDenseDerivation_apply (q : Fin S.trdeg) (a : algClosureInCompletion K) : S.partialDenseDerivation q a = ((S.partialDense q a : algClosureInCompletion K) : Ω) := rfl

theorem derivationToFun_coe_Ka (θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (a : algClosureInCompletion K) : derivationToFun θ a = ((θ a : algClosureInCompletion K) : Ω) := by
  unfold derivationToFun; rw [dif_pos a.2]

theorem partialDenseDerivation_eq_zero_of_mem_towerTopField (hdz : S.PartialDenseExists) (q : Fin S.trdeg) (a : algClosureInCompletion K) (ha : (a : Ω) ∈ S.towerTopField) : S.partialDenseDerivation q a = 0 := by
  have := (dz_spec S hdz q).1 ⟨a, ha⟩
  rwa [show ((⟨(a : Ω), ha⟩ : S.towerTopField) : Ω) = ((a : algClosureInCompletion K) : Ω) from rfl, derivationToFun_coe_Ka] at this

theorem partialDenseDerivation_zKa (hstd : S.IsStandard) (hdz : S.PartialDenseExists) (q l : Fin S.trdeg) :
    S.partialDenseDerivation q (zKa S hstd l) = if l = q then 1 else 0 := by
  have := (dz_spec S hdz q).2 l
  rwa [show S.denseBlock l = ((zKa S hstd l : algClosureInCompletion K) : Ω) from rfl, derivationToFun_coe_Ka] at this

theorem partialDenseDerivation_mem_Wz (hdz : S.PartialDenseExists) (q : Fin S.trdeg) : S.partialDenseDerivation q ∈ S.relativeDerivations := fun a ha => partialDenseDerivation_eq_zero_of_mem_towerTopField S hdz q a ha

theorem sum_derivation_apply_Ka {ι : Type*} (s : Finset ι) (f : ι → Derivation k (algClosureInCompletion K) Ω) (a : algClosureInCompletion K) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem eq_zero_of_kills_towerTopField_and_z (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (δ : Derivation k (algClosureInCompletion K) Ω)
    (h1 : δ ∈ S.relativeDerivations) (h2 : ∀ l, δ (zKa S hstd l) = 0) : δ = 0 := by
  ext a
  refine eq_zero_of_isAlgebraic_constantsKa hstd.standard δ a (isAlgebraic_of_le_intermediateField ?_ (isAlgebraic_adjoin_towerTopField_z S hstd hB a))
  rw [IntermediateField.adjoin_le_iff]
  rintro w (hw | ⟨l, rfl⟩)
  · exact mem_constantsKa δ (a := ⟨w, towerTopField_le_Ka_of_isStandard S hstd hB hw⟩) (h1 _ hw)
  · exact mem_constantsKa δ (h2 l)

theorem eq_sum_partialDenseDerivation_of_mem_Wz (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) (θ : Derivation k (algClosureInCompletion K) Ω)
    (hθ : θ ∈ S.relativeDerivations) : θ = ∑ q, θ (zKa S hstd q) • S.partialDenseDerivation q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_kills_towerTopField_and_z S hstd hB _ (sub_mem hθ (Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (partialDenseDerivation_mem_Wz S hdz q))) (fun l => ?_)
  rw [Derivation.sub_apply, sum_derivation_apply_Ka]
  simp [partialDenseDerivation_zKa S hstd hdz, mul_ite]

def dzBasis (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) : Module.Basis (Fin S.trdeg) Ω S.relativeDerivations :=
  Module.Basis.mk (v := fun q => (⟨S.partialDenseDerivation q, partialDenseDerivation_mem_Wz S hdz q⟩ : S.relativeDerivations))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg l
      have := congrArg (fun x : S.relativeDerivations => (x : Derivation k (algClosureInCompletion K) Ω) (zKa S hstd l)) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at this
      rw [sum_derivation_apply_Ka] at this
      simpa [partialDenseDerivation_zKa S hstd hdz, mul_ite] using this)
    (by
      rintro ⟨θ, hθ⟩ -
      have h := eq_sum_partialDenseDerivation_of_mem_Wz S hstd hB hdz θ hθ
      have : (⟨θ, hθ⟩ : S.relativeDerivations) = ∑ q, θ (zKa S hstd q) • (⟨S.partialDenseDerivation q, partialDenseDerivation_mem_Wz S hdz q⟩ : S.relativeDerivations) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul]
        exact h
      rw [this]
      exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))

theorem dzBasis_apply (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) (q : Fin S.trdeg) :
    ((dzBasis S hstd hB hdz q : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = S.partialDenseDerivation q := by
  simp [dzBasis]

def restrictNNa : normalSubmodule K →ₗ[Ω] Module.Dual Ω S.relativeDerivations := (S.relativeDerivations.subtype.dualMap).domRestrict (normalSubmodule K)

theorem restrictNNa_apply (ω : normalSubmodule K) : restrictNNa S ω = S.restrictToRelative ω := rfl

theorem restrictNNa_bijective (hc : IsCompl (boundedDerivationsRestricted K) S.relativeDerivations) : Function.Bijective (restrictNNa S) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨ω, hω⟩ h0
    ext1
    apply LinearMap.ext
    intro x
    have hx : x ∈ boundedDerivationsRestricted K ⊔ S.relativeDerivations := by rw [hc.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    have e1 : ω u = 0 := (Submodule.mem_dualAnnihilator ω).mp hω u hu
    have e2 : ω w = 0 := by
      have := congrArg (fun f : Module.Dual Ω S.relativeDerivations => f ⟨w, hw⟩) h0
      simpa [restrictNNa_apply, DenseBlockData.restrictToRelative] using this
    simp [map_add, e1, e2]
  · intro lam
    let P := Submodule.projectionOnto S.relativeDerivations (boundedDerivationsRestricted K) hc.symm
    refine ⟨⟨lam ∘ₗ P, (Submodule.mem_dualAnnihilator _).mpr fun u hu => ?_⟩, ?_⟩
    · simp [P, Submodule.projectionOnto_apply_right hc.symm ⟨u, hu⟩]
    · apply LinearMap.ext
      intro w
      simp [restrictNNa_apply, DenseBlockData.restrictToRelative, P, Submodule.projectionOnto_apply_left hc.symm w]

theorem restrictToRelative_add (ω ω' : DerivationDual k (algClosureInCompletion K) Ω) : S.restrictToRelative (ω + ω') = S.restrictToRelative ω + S.restrictToRelative ω' := rfl
theorem restrictToRelative_smul (g : Ω) (ω : DerivationDual k (algClosureInCompletion K) Ω) : S.restrictToRelative (g • ω) = g • S.restrictToRelative ω := rfl
theorem restrictToRelative_zero : S.restrictToRelative (0 : DerivationDual k (algClosureInCompletion K) Ω) = 0 := rfl

theorem lieDeriv_mem_normalSubmodule (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hext : ExtendsDerivation S.derivation S.extendedDerivation)
    (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ω ∈ normalSubmodule K) : lieDeriv hext ω ∈ normalSubmodule K := by
  unfold normalSubmodule at *
  rw [Submodule.mem_dualAnnihilator] at *
  rintro x ⟨θ, hθ, rfl⟩
  have hDD := (extendedDerivation_mem_boundedDerivations_and_eq_Df S hstd hC15 hB).1
  have hbr : ⁅S.extendedDerivation, θ⁆ ∈ boundedDerivations k Ω := (hC15.2.2.2.2.2.2.2.2 _ _ hDD hθ).1
  have e : derivationBracket hext (derivationRestrictKa K θ) = derivationRestrictKa K ⁅S.extendedDerivation, θ⁆ := by
    ext a
    have ha : S.extendedDerivation (a : Ω) = ((S.derivation a : algClosureInCompletion K) : Ω) := hext a
    show S.extendedDerivation (θ (a : Ω)) - θ ((S.derivation a : algClosureInCompletion K) : Ω) = ⁅S.extendedDerivation, θ⁆ (a : Ω)
    rw [Derivation.commutator_apply, ha]
  rw [lieDeriv_apply, e, hω _ ⟨θ, hθ, rfl⟩, hω _ ⟨_, hbr, rfl⟩, map_zero, sub_zero]

theorem liftToNormal_spec (hc : IsCompl (boundedDerivationsRestricted K) S.relativeDerivations) (lam : Module.Dual Ω S.relativeDerivations) :
    S.liftToNormal lam ∈ normalSubmodule K ∧ S.restrictToRelative (S.liftToNormal lam) = lam := by
  have hex : ∃ ω ∈ normalSubmodule K, S.restrictToRelative ω = lam := by
    obtain ⟨ω, hω⟩ := (restrictNNa_bijective S hc).2 lam
    exact ⟨ω, ω.2, hω⟩
  unfold DenseBlockData.liftToNormal; rw [dif_pos hex]; exact hex.choose_spec

theorem liftToNormal_restrictToRelative (hc : IsCompl (boundedDerivationsRestricted K) S.relativeDerivations) (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ω ∈ normalSubmodule K) :
    S.liftToNormal (S.restrictToRelative ω) = ω := by
  have h := liftToNormal_spec S hc (S.restrictToRelative ω)
  have := (restrictNNa_bijective S hc).1 (a₁ := ⟨_, h.1⟩) (a₂ := ⟨ω, hω⟩) h.2
  exact congrArg Subtype.val this

theorem liftToNormal_add (hc : IsCompl (boundedDerivationsRestricted K) S.relativeDerivations) (a b : Module.Dual Ω S.relativeDerivations) :
    S.liftToNormal (a + b) = S.liftToNormal a + S.liftToNormal b := by
  have ha := liftToNormal_spec S hc a
  have hb := liftToNormal_spec S hc b
  have := liftToNormal_restrictToRelative S hc _ (add_mem ha.1 hb.1)
  rwa [restrictToRelative_add, ha.2, hb.2] at this

theorem liftToNormal_smul (hc : IsCompl (boundedDerivationsRestricted K) S.relativeDerivations) (g : Ω) (a : Module.Dual Ω S.relativeDerivations) :
    S.liftToNormal (g • a) = g • S.liftToNormal a := by
  have ha := liftToNormal_spec S hc a
  have := liftToNormal_restrictToRelative S hc _ (Submodule.smul_mem _ g ha.1)
  rwa [restrictToRelative_smul, ha.2] at this

end

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem derivationRestrictKa_injective_on_boundedDerivations_and_isCompl_Wz (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) : S.RestrictInjectiveIsCompl := fun hstd =>
  derivationRestrictKa_injOn_boundedDerivations_and_isCompl_Wz S hstd hC15 hB

theorem normalSubmodule_finrank_eq_and_restrictToRelative_bijective_of_partialDenseExists (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) : S.AnnihilatorFinrankRestrictBijective := by
  intro hstd _
  have hc := (derivationRestrictKa_injOn_boundedDerivations_and_isCompl_Wz S hstd hC15 hB).2
  have bij := restrictNNa_bijective S hc
  let e := LinearEquiv.ofBijective (restrictNNa S) bij
  let b := dzBasis S hstd hB hdz
  have : Module.Finite Ω S.relativeDerivations := Module.Finite.of_basis b
  have : Module.Finite Ω (Module.Dual Ω S.relativeDerivations) := Module.Finite.of_basis b.dualBasis
  have hfin : FiniteDimensional Ω (normalSubmodule K) := LinearEquiv.finiteDimensional e.symm
  refine ⟨hfin, ?_, bij, fun hext ω hω => lieDeriv_mem_normalSubmodule S hstd hC15 hB hext ω hω⟩
  rw [e.finrank_eq, Module.finrank_eq_card_basis b.dualBasis, Fintype.card_fin]

theorem normalConnection_isConnection (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) : S.NablaIsConnection := by
  intro hstd _ hext
  have hc := (derivationRestrictKa_injOn_boundedDerivations_and_isCompl_Wz S hstd hC15 hB).2
  refine ⟨fun ω hω => by unfold normalConnection; rw [liftToNormal_restrictToRelative S hc ω hω], ?_⟩
  refine ⟨{ toFun := S.normalConnection hext, map_zero' := ?_, map_add' := ?_ }, fun _ => rfl, ?_⟩
  · unfold normalConnection
    rw [show (0 : Module.Dual Ω S.relativeDerivations) = S.restrictToRelative 0 from rfl, liftToNormal_restrictToRelative S hc 0 (zero_mem _)]
    rw [show lieDeriv hext (0 : DerivationDual k (algClosureInCompletion K) Ω) = 0 from (lieDerivHom hext).map_zero]
  · intro a b
    unfold normalConnection
    rw [liftToNormal_add S hc, lieDeriv_add, restrictToRelative_add]
  · intro g m
    show S.normalConnection hext (g • m) = S.extendedDerivation g • m + g • S.normalConnection hext m
    have hm := (liftToNormal_spec S hc m).2
    unfold normalConnection
    rw [liftToNormal_smul S hc, lieDeriv_smul, restrictToRelative_add, restrictToRelative_smul, restrictToRelative_smul, hm]

end DenseBlockData

end

end Foliation.Curves.Local.NormalModule
