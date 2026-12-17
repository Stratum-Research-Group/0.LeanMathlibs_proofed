import Desingularization.SemistableReduction.PthRootSeries.RenameAlongEquiv
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming

section
variable {k : Type u} [Field k]

theorem isSeparable_sup_adjoin_of_isSeparatingTranscendenceBasisOver {K : Type u} [Field K] [Algebra k K] (M B₀ : IntermediateField k K)
    {L : Type u} [Field L] [Algebra k L] (φ : M ≃ₐ[k] L) (B : IntermediateField k L) {m : ℕ}
    (y : Fin m → L) (hB : ∀ h : M, (h : K) ∈ B₀ ↔ φ h ∈ B) (hy : IsSeparatingTranscendenceBasisOver B y) (h : M) :
    IsSeparable (B₀ ⊔ IntermediateField.adjoin k (Set.range fun l => ((φ.symm (y l) : M) : K)) :
      IntermediateField k K) (h : K) := by
  set F₀ : IntermediateField k K :=
    B₀ ⊔ IntermediateField.adjoin k (Set.range fun l => ((φ.symm (y l) : M) : K))
  let ψk : L →ₐ[k] K := M.val.comp φ.symm.toAlgHom
  have hψ : ∀ x, ψk x = ((φ.symm x : M) : K) := fun x => rfl
  set C := IntermediateField.comap ψk F₀
  have hBC : B ≤ C := by
    intro b hb
    show ψk b ∈ F₀
    refine le_sup_left (a := B₀) ?_
    rw [hψ, hB]
    simpa using hb
  have hadj : IntermediateField.adjoin B (Set.range y) ≤ IntermediateField.extendScalars hBC := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_extendScalars]
    show ψk (y l) ∈ F₀
    exact le_sup_right (a := B₀) (IntermediateField.subset_adjoin k _ ⟨l, rfl⟩)
  have hmem : ∀ z : IntermediateField.adjoin B (Set.range y), ψk (z : L) ∈ F₀ := fun z =>
    (IntermediateField.mem_extendScalars hBC).1 (hadj z.2)
  let θ : IntermediateField.adjoin B (Set.range y) →+* F₀ :=
    { toFun := fun z => ⟨ψk z, hmem z⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have := isSeparable_map_of_isSeparable θ ψk.toRingHom (fun z => rfl) (hy.2 (φ h))
  simpa [hψ] using this

theorem isUniversalPolydisc_comp_of_isFiberSystem (hHom : UniversalPolydiscFiberIsHomogeneous k) {K P : Type u} [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P) (M B₀ : IntermediateField k K)
    {L : Type u} [Field L] [Algebra k L] (φ : M ≃ₐ[k] L) (B : IntermediateField k L) {m : ℕ}
    (y : Fin m → L) (Ψ : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hle : B₀ ≤ M)
    (hB : ∀ h : M, (h : K) ∈ B₀ ↔ φ h ∈ B) (hy : IsSeparatingTranscendenceBasisOver B y)
    (hF : IsUniversalPolydiscFiber B y (η.comp (M.val.comp φ.symm.toAlgHom)) Ψ) :
    AffinoidFrames.IsUniversalPolydisc η M B₀ (Ψ.comp φ.toAlgHom) where
  const h := by
    have := hF.ctr.const (φ h)
    simpa using this
  contr h I := by
    have := hF.ctr.contr (φ h) I
    simpa using this
  le := hle
  base h hh := by
    have := hF.ctr.cst (φ h) ((hB h).1 hh)
    simpa using this
  et := by
    refine ⟨fun l => φ.symm (y l), ?_, isSeparable_sup_adjoin_of_isSeparatingTranscendenceBasisOver M B₀ φ B y hB hy⟩
    have hc := (hHom L P m B y _ Ψ hP hy hF).1
    simpa using hc
  max := by
    intro E m' Ψ' hc hcontr hbase
    let Ψ'' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m' E.Q := Ψ'.comp φ.symm.toAlgHom
    have hctr : IsContractivePolydiscMap B (E.i.comp (η.comp (M.val.comp φ.symm.toAlgHom))) Ψ'' :=
      { const := fun x => by simpa [Ψ''] using hc (φ.symm x)
        contr := fun x I => by
          have := hcontr (φ.symm x) I
          simpa [Ψ'', E.iso] using this
        cst := fun b hb => by
          have := hbase (φ.symm b) ((hB _).2 (by simpa using hb))
          simpa [Ψ''] using this }
    obtain ⟨τ, hτ, heq⟩ := hF.univ E.Q E.i E.iso (Fin m') Ψ'' hctr
    refine ⟨τ, fun l => ⟨(hτ l).1, (hτ l).2⟩, fun h => ?_⟩
    have := heq (φ h)
    simpa [Ψ''] using this

end

section
variable {k : Type u} [Field k]

def finEquivVertical (n j : ℕ) : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun l := ⟨⟨j + l, by omega⟩, by simp⟩
  invFun v := ⟨v.1 - j, by have := v.1.2; have := v.2; omega⟩
  left_inv l := by ext; simp
  right_inv v := by ext; simp; have := v.2; omega

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem isSeparatingTranscendenceBasisOver_adjoinInitial {K : Type u} [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K) (ht : IsSeparatingTranscendenceBasis k t)
    (j : ℕ) : IsSeparatingTranscendenceBasisOver (AffinoidFrames.adjoinInitial k t j) (fun l : Fin (n - j) => t (finEquivVertical n j l).1) := by
  constructor
  · have h1 := ht.1.adjoin_of_disjoint (s := {m : Fin n | (m : ℕ) < j})
      (t := {m : Fin n | j ≤ (m : ℕ)}) (Set.disjoint_left.2 fun m h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    have h2 := (IntermediateField.algebraicIndependent_adjoin_iff).2 h1
    exact h2.comp (fun l => ⟨(finEquivVertical n j l).1, (finEquivVertical n j l).2⟩) (fun a b hab => by
      apply (finEquivVertical n j).injective
      exact Subtype.ext (congrArg Subtype.val hab))
  · intro g
    set F₀ := IntermediateField.adjoin (AffinoidFrames.adjoinInitial k t j)
      (Set.range fun l : Fin (n - j) => t (finEquivVertical n j l).1)
    have hle : IntermediateField.adjoin k (Set.range t) ≤ F₀.restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      by_cases hi : (i : ℕ) < j
      · have hb : t i ∈ AffinoidFrames.adjoinInitial k t j := IntermediateField.subset_adjoin k _ ⟨i, hi, rfl⟩
        exact IntermediateField.algebraMap_mem F₀ (⟨t i, hb⟩ : AffinoidFrames.adjoinInitial k t j)
      · refine IntermediateField.subset_adjoin _ _ ⟨(finEquivVertical n j).symm ⟨i, by omega⟩, ?_⟩
        simp
    let θ : IntermediateField.adjoin k (Set.range t) →+* F₀ :=
      { toFun := fun z => ⟨z, hle z.2⟩
        map_one' := rfl
        map_mul' := fun a b => rfl
        map_zero' := rfl
        map_add' := fun a b => rfl }
    exact isSeparable_map_of_isSeparable θ (RingHom.id K) (fun z => rfl) (ht.2 g)

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming
