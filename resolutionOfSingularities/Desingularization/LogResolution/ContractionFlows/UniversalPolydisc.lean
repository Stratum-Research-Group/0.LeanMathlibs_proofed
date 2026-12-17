import Desingularization.LogResolution.ContractionFlows.FiberSystemRenaming
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

section
variable {k : Type u} [Field k]

theorem isUniversalPolydisc_of_isFiberSystem (hHom : FiberSystemHomogeneous k) {K P : Type u} [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P) (M B₀ : IntermediateField k K)
    {L : Type u} [Field L] [Algebra k L] (φ : M ≃ₐ[k] L) (B : IntermediateField k L) {m : ℕ}
    (y : Fin m → L) (Ψ : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hle : B₀ ≤ M)
    (hB : ∀ h : M, (h : K) ∈ B₀ ↔ φ h ∈ B) (hy : IsRelativePBasis B y)
    (hF : IsFiberSystem B y (η.comp (M.val.comp φ.symm.toAlgHom)) Ψ) (hSm : DeckTransformations.CardLtResidueField (Set.range η)) :
    DeckTransformations.IsUniversalPolydisc η M B₀ (Ψ.comp φ.toAlgHom) where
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
    have hSm' : DeckTransformations.CardLtResidueField (Set.range (η.comp (M.val.comp φ.symm.toAlgHom))) :=
      ⟨lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)) hSm.1, hSm.2⟩
    obtain ⟨l, tb, hBt, hpb⟩ := hy
    refine ⟨fun l => φ.symm (y l), ?_, l, fun i => φ.symm (tb i), ?_, ?_⟩
    · have hc := (hHom L P m B y _ Ψ hP ⟨l, tb, hBt, hpb⟩ hF hSm').1
      simpa using hc
    · ext x
      simp only [SetLike.mem_coe]
      constructor
      · intro hx
        have hxM : x ∈ M := hle hx
        have h1 : φ ⟨x, hxM⟩ ∈ B := (hB ⟨x, hxM⟩).1 hx
        rw [hBt] at h1
        have h2 : (⟨x, hxM⟩ : M) ∈ (IntermediateField.adjoin k (Set.range tb)).map
            (φ.symm : L →ₐ[k] M) := ⟨φ ⟨x, hxM⟩, h1, by simp⟩
        rw [IntermediateField.adjoin_map, ← Set.range_comp] at h2
        have h3 : x ∈ ((IntermediateField.adjoin k (Set.range ((φ.symm : L →ₐ[k] M) ∘ tb))).map M.val) :=
          ⟨⟨x, hxM⟩, h2, rfl⟩
        rw [IntermediateField.adjoin_map, ← Set.range_comp] at h3
        exact h3
      · intro hx
        have hx' : x ∈ (IntermediateField.adjoin k (Set.range fun i => φ.symm (tb i))).map M.val := by
          rw [IntermediateField.adjoin_map, ← Set.range_comp]; exact hx
        obtain ⟨z, hz, rfl⟩ := hx'
        have hz' : z ∈ (IntermediateField.adjoin k (Set.range tb)).map (φ.symm : L →ₐ[k] M) := by
          rw [IntermediateField.adjoin_map, ← Set.range_comp]; exact hz
        obtain ⟨w, hw, hwz⟩ := hz'
        rw [← hBt] at hw
        have : φ z ∈ B := by rw [← hwz]; simpa using hw
        exact (hB z).2 this
    · have h1 := PBasisRingExpChar.isPBasis_ringExpChar_ringEquiv (φ.symm : L ≃+* M) hpb
      rw [PBasisRingExpChar.isPBasis_intermediateField_iff_isPBasis_ringExpChar M] at h1
      have h2 : (fun i => (φ.symm : L ≃+* M) (Sum.elim tb y i)) =
          Sum.elim (fun i => φ.symm (tb i)) (fun l => φ.symm (y l)) := by
        funext i; cases i <;> rfl
      rw [h2] at h1
      exact h1
  max := by
    intro E m' Ψ' hc hcontr hbase
    let Ψ'' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m' E.Q := Ψ'.comp φ.symm.toAlgHom
    have hctr : IsContractingPolydisc B (E.i.comp (η.comp (M.val.comp φ.symm.toAlgHom))) Ψ'' :=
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

def verticalIndexEquiv (n j : ℕ) : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun l := ⟨⟨j + l, by omega⟩, by simp⟩
  invFun v := ⟨v.1 - j, by have := v.1.2; have := v.2; omega⟩
  left_inv l := by ext; simp
  right_inv v := by ext; simp; have := v.2; omega

noncomputable def baseSumVerticalEquiv (n j : ℕ) : Fin (min j n) ⊕ Fin (n - j) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (fun i => ⟨i, lt_of_lt_of_le i.2 (min_le_right _ _)⟩)
      (fun l => (verticalIndexEquiv n j l).1)) (by
    constructor
    · rintro (a | a) (b | b) h
      · simp only [Sum.elim_inl, Fin.mk.injEq] at h; rw [Fin.ext h]
      · simp only [Sum.elim_inl, Sum.elim_inr, verticalIndexEquiv, Equiv.coe_fn_mk, Fin.ext_iff] at h
        have := a.2; have := min_le_left j n; omega
      · simp only [Sum.elim_inl, Sum.elim_inr, verticalIndexEquiv, Equiv.coe_fn_mk, Fin.ext_iff] at h
        have := b.2; have := min_le_left j n; omega
      · simp only [Sum.elim_inr, verticalIndexEquiv, Equiv.coe_fn_mk, Fin.ext_iff] at h
        rw [Fin.ext (by omega : (a : ℕ) = b)]
    · intro m
      by_cases hm : (m : ℕ) < j
      · exact ⟨Sum.inl ⟨m, lt_min hm m.2⟩, rfl⟩
      · refine ⟨Sum.inr ⟨m - j, by have := m.2; omega⟩, ?_⟩
        simp only [Sum.elim_inr, verticalIndexEquiv, Equiv.coe_fn_mk]
        ext; simp; omega)

theorem isRelativePBasis_baseSubfield_of_isSeparatingBasis {K : Type u} [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (j : ℕ) : IsRelativePBasis (DeckTransformations.baseSubfield k t j) (fun l : Fin (n - j) => t (verticalIndexEquiv n j l).1) := by
  refine ⟨min j n, fun i => t ⟨i, lt_of_lt_of_le i.2 (min_le_right _ _)⟩, ?_, ?_⟩
  · unfold DeckTransformations.baseSubfield
    congr 1
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, lt_min hm m.2⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, lt_of_lt_of_le i.2 (min_le_left _ _), rfl⟩
  · have h := PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv (baseSumVerticalEquiv n j) (show Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis t from ht)
    have e : (fun i => t (baseSumVerticalEquiv n j i)) = Sum.elim (fun i : Fin (min j n) =>
        t ⟨i, lt_of_lt_of_le i.2 (min_le_right _ _)⟩) (fun l : Fin (n - j) => t (verticalIndexEquiv n j l).1) := by
      funext i; cases i <;> rfl
    rw [e] at h
    exact h

end

end Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem
