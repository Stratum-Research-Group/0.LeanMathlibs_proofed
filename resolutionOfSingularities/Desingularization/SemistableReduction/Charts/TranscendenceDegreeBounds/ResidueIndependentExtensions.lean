import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselization
import Desingularization.Statements
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.StatementDefinitionsSupplement
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace TranscendenceDegreeBounds
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable {κ : Type u} [Field κ] [Algebra k κ]

theorem mem_matroid_closure_iff_isAlgebraic (X : Set κ) (b : κ) :
    b ∈ (AlgebraicIndependent.matroid k κ).closure X ↔ IsAlgebraic (Algebra.adjoin k X) b := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]

theorem mem_matroid_closure_of_isAlgebraic (X : Set κ) {a : κ}
    (h : IsAlgebraic (IntermediateField.adjoin k X) a) :
    a ∈ (AlgebraicIndependent.matroid k κ).closure X := by
  exact (mem_matroid_closure_iff_isAlgebraic X a).2 (IntermediateField.isAlgebraic_adjoin_iff.1 h)

end

theorem exists_residueIndependent_extension (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {s' c' s : ℕ} (W' : Fin s' → Ω)
    (ζ : Fin c' → Ω) (hW' : Desingularization.AlgebraicIndependentResidues k w W') (hζ : ∀ l, w (ζ l) = 1) (R : Subalgebra k Ω)
    (hR : ∀ f ∈ R, w f ≤ 1) (hsep : Desingularization.SemistableReduction.LocalMonomialization.ResidueSeparableOver w R W') (W0 : Fin s → Ω) (hW0 : Desingularization.AlgebraicIndependentResidues k w W0)
    (hW0e : ∀ i, ∃ e ∈ R, ∃ γ : Fin c' → ℤ, W0 i = e * Desingularization.SemistableReduction.LocalMonomialization.laurentMonomial ζ γ) :
    ∃ (n : ℕ) (V : Fin n → Fin s' ⊕ Fin c'), Function.Injective V ∧ (∀ i, ∃ t, V t = Sum.inl i) ∧
      Desingularization.AlgebraicIndependentResidues k w (fun t => Sum.elim W' ζ (V t)) ∧ s ≤ n := by
  classical
  obtain ⟨κ, _, _, ρ, -, hρ⟩ :=
    Desingularization.SemistableReduction.LocalMonomialization.exists_surjective_residue_algHom hw
  let B := Desingularization.SemistableReduction.LocalMonomialization.valuationSubalgebra hw
  have memB : ∀ x : Ω, w x ≤ 1 → x ∈ B := fun x h => h
  
  let res : Ω → κ := fun x => if h : w x ≤ 1 then ρ ⟨x, memB x h⟩ else 0
  have res_eq : ∀ (x : Ω) (h : w x ≤ 1), res x = ρ ⟨x, memB x h⟩ := fun x h => dif_pos h
  have res_of_mem : ∀ y : B, res (y : Ω) = ρ y := fun y => res_eq _ y.2
  have res_mul : ∀ x y : Ω, w x ≤ 1 → w y ≤ 1 → res (x * y) = res x * res y := by
    intro x y hx hy
    have hxy : w (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
    rw [res_eq _ hxy, res_eq _ hx, res_eq _ hy, ← map_mul]
    rfl
  have res_one : res 1 = 1 := by
    rw [res_eq 1 (map_one w).le]
    exact map_one ρ
  
  have indep_iff : ∀ {m : ℕ} (g : Fin m → Ω), (∀ i, w (g i) ≤ 1) →
      (Desingularization.AlgebraicIndependentResidues k w g ↔
        AlgebraicIndependent k (fun i => res (g i))) := by
    intro m g hg
    let gB : Fin m → B := fun i => ⟨g i, memB _ (hg i)⟩
    have hcoe : ∀ P : MvPolynomial (Fin m) k,
        MvPolynomial.aeval g P = ((MvPolynomial.aeval gB P : B) : Ω) := by
      intro P
      exact (MvPolynomial.comp_aeval_apply (f := gB) B.val P).symm
    have hres : ∀ P : MvPolynomial (Fin m) k,
        res (MvPolynomial.aeval g P) = MvPolynomial.aeval (fun i => res (g i)) P := by
      intro P
      rw [hcoe, res_of_mem, MvPolynomial.comp_aeval_apply]
      have hfun : (fun i => ρ (gB i)) = fun i => res (g i) :=
        funext fun i => (res_of_mem (gB i)).symm
      rw [hfun]
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    constructor
    · intro h P hP
      by_contra hne
      have h1 := h P hne
      rw [← hres, hcoe, res_of_mem, hρ] at hP
      rw [hcoe] at h1
      exact absurd h1 (ne_of_lt hP)
    · intro h P hne
      have hle : w (MvPolynomial.aeval g P) ≤ 1 := by
        rw [hcoe]; exact (MvPolynomial.aeval gB P).2
      refine le_antisymm hle (not_lt.1 fun hlt => hne (h P ?_))
      rw [← hres, hcoe, res_of_mem, hρ, ← hcoe]
      exact hlt
  have val_one : ∀ {m : ℕ} (g : Fin m → Ω), Desingularization.AlgebraicIndependentResidues k w g →
      ∀ i, w (g i) = 1 := by
    intro m g hg i
    simpa using hg (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  have hW'1 := val_one W' hW'
  let f : Fin s' ⊕ Fin c' → Ω := Sum.elim W' ζ
  have hf : ∀ i, w (f i) ≤ 1 := by
    rintro (i | l)
    · exact (hW'1 i).le
    · exact (hζ l).le
  let r : Fin s' ⊕ Fin c' → κ := fun i => res (f i)
  let M := AlgebraicIndependent.matroid k κ
  have hME : M.E = Set.univ := AlgebraicIndependent.matroid_e k κ
  have hinl : AlgebraicIndependent k (fun i => r (Sum.inl i)) :=
    (indep_iff W' fun i => (hW'1 i).le).1 hW'
  have hI0 : (M.comap r).Indep (Set.range Sum.inl) := by
    rw [Matroid.comap_indep_iff]
    refine ⟨?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff, ← Set.range_comp]
      exact hinl.to_subtype_range
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [hinl.injective hij]
  
  obtain ⟨J, hJ, hIJ⟩ := hI0.subset_isBasis_of_subset (Set.subset_univ _)
    (by simp [Matroid.comap_ground_eq, hME])
  have hJind := Matroid.comap_indep_iff.1 hJ.indep
  have hclos : ∀ i, r i ∈ M.closure (r '' J) := by
    intro i
    have := hJ.subset_closure (Set.mem_univ i)
    rwa [Matroid.comap_closure_eq] at this
  let K0 := IntermediateField.adjoin k (r '' J)
  let T := algebraicClosure K0 κ
  have memC : ∀ x, x ∈ M.closure (r '' J) ↔ x ∈ T := by
    intro x
    rw [mem_algebraicClosure_iff, IntermediateField.isAlgebraic_adjoin_iff]
    exact mem_matroid_closure_iff_isAlgebraic _ x
  have hrT : ∀ i, r i ∈ T := fun i => (memC _).1 (hclos i)
  
  have Qmul : ∀ x y : Ω, (w x = 1 ∧ res x ∈ T) → (w y = 1 ∧ res y ∈ T) →
      (w (x * y) = 1 ∧ res (x * y) ∈ T) := by
    rintro x y ⟨hx, hxT⟩ ⟨hy, hyT⟩
    refine ⟨by rw [map_mul, hx, hy, one_mul], ?_⟩
    rw [res_mul x y hx.le hy.le]
    exact T.mul_mem hxT hyT
  have Qone : w (1 : Ω) = 1 ∧ res 1 ∈ T := ⟨map_one w, by rw [res_one]; exact T.one_mem⟩
  have Qinv : ∀ x : Ω, (w x = 1 ∧ res x ∈ T) → (w x⁻¹ = 1 ∧ res x⁻¹ ∈ T) := by
    rintro x ⟨hx, hxT⟩
    have hx' : w x⁻¹ = 1 := by rw [map_inv₀, hx, inv_one]
    refine ⟨hx', ?_⟩
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, map_zero] at hx
      exact zero_ne_one hx
    have hprod : res x⁻¹ * res x = 1 := by
      rw [← res_mul _ _ hx'.le hx.le, inv_mul_cancel₀ hx0, res_one]
    rw [eq_inv_of_mul_eq_one_left hprod]
    exact T.inv_mem hxT
  have Qpow : ∀ (x : Ω) (n : ℕ), (w x = 1 ∧ res x ∈ T) → (w (x ^ n) = 1 ∧ res (x ^ n) ∈ T) := by
    intro x n hx
    induction n with
    | zero => rw [pow_zero]; exact Qone
    | succ n ih => rw [pow_succ]; exact Qmul _ _ ih hx
  have Qzpow : ∀ (x : Ω) (n : ℤ), (w x = 1 ∧ res x ∈ T) → (w (x ^ n) = 1 ∧ res (x ^ n) ∈ T) := by
    intro x n hx
    cases n with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact Qpow x n hx
    | negSucc n => rw [zpow_negSucc]; exact Qinv _ (Qpow x (n + 1) hx)
  have hmono : ∀ γ : Fin c' → ℤ,
      w (Desingularization.SemistableReduction.LocalMonomialization.laurentMonomial ζ γ) = 1 ∧
        res (Desingularization.SemistableReduction.LocalMonomialization.laurentMonomial ζ γ) ∈ T := by
    intro γ
    unfold Desingularization.SemistableReduction.LocalMonomialization.laurentMonomial
    exact Finset.prod_induction _ (fun x => w x = 1 ∧ res x ∈ T) Qmul Qone
      (fun l _ => Qzpow _ _ ⟨hζ l, hrT (Sum.inr l)⟩)
  
  have hRB : R ≤ B := fun x hx => memB x (hR x hx)
  let WB : Fin s' → B := fun l => ⟨W' l, memB _ (hW'1 l).le⟩
  have hsep' :=
    (Desingularization.SemistableReduction.LocalMonomialization.residueSeparableOver_iff
      hw ρ hρ hRB WB).1 hsep
  have heT : ∀ e ∈ R, res e ∈ T := by
    intro e he
    have h1 := (hsep' e he).isIntegral.isAlgebraic
    have h2 := mem_matroid_closure_of_isAlgebraic _ h1
    have h3 : (Set.range fun l => ρ (WB l)) ⊆ r '' J := by
      rintro _ ⟨l, rfl⟩
      exact ⟨Sum.inl l, hIJ ⟨l, rfl⟩, res_of_mem (WB l)⟩
    have h4 := M.closure_subset_closure h3 h2
    rw [res_eq e (hR e he)]
    exact (memC _).1 h4
  have hW0T : ∀ i, res (W0 i) ∈ T := by
    intro i
    obtain ⟨e, he, γ, hγ⟩ := hW0e i
    obtain ⟨hm1, hmT⟩ := hmono γ
    rw [hγ, res_mul _ _ (hR e he) hm1.le]
    exact T.mul_mem (heT e he) hmT
  
  have hW01 := val_one W0 hW0
  have hg0 : AlgebraicIndependent k (fun i => res (W0 i)) :=
    (indep_iff W0 fun i => (hW01 i).le).1 hW0
  have hg0M : M.Indep (Set.range fun i => res (W0 i)) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hg0.to_subtype_range
  have hsub : (Set.range fun i => res (W0 i)) ⊆ M.closure (r '' J) := by
    rintro _ ⟨i, rfl⟩
    exact (memC _).2 (hW0T i)
  have hle := hg0M.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at hle
  have hcard : (Set.range fun i => res (W0 i)).encard = s := by
    rw [← Set.image_univ, hg0.injective.injOn.encard_image]
    simp
  have hJfin : J.Finite := Set.toFinite J
  let Jf := hJfin.toFinset
  have hJcard : (r '' J).encard ≤ Jf.card :=
    (Set.encard_image_le r J).trans hJfin.encard_eq_coe_toFinset_card.le
  have hfam : AlgebraicIndependent k (fun j : J => r j) := by
    have h1 : AlgebraicIndependent k (Subtype.val : (r '' J) → κ) :=
      AlgebraicIndependent.matroid_indep_iff.1 hJind.1
    exact h1.comp (fun j : J => (⟨r j, Set.mem_image_of_mem r j.2⟩ : r '' J))
      (fun a b hab => Subtype.ext (hJind.2 a.2 b.2 (congrArg Subtype.val hab)))
  refine ⟨Jf.card, fun t => (Jf.equivFin.symm t : Fin s' ⊕ Fin c'), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Jf.equivFin.symm.injective (Subtype.ext hab)
  · intro i
    refine ⟨Jf.equivFin ⟨Sum.inl i, hJfin.mem_toFinset.2 (hIJ ⟨i, rfl⟩)⟩, ?_⟩
    simp
  · refine (indep_iff (fun t => Sum.elim W' ζ (Jf.equivFin.symm t : Fin s' ⊕ Fin c'))
      (fun t => hf _)).2 ?_
    exact hfam.comp
      (fun t => (⟨(Jf.equivFin.symm t : Fin s' ⊕ Fin c'),
        hJfin.mem_toFinset.1 (Jf.equivFin.symm t).2⟩ : J))
      (fun a b hab => Jf.equivFin.symm.injective (Subtype.ext (congrArg (fun x : J => (x : Fin s' ⊕ Fin c')) hab)))
  · have := hle.trans ((M.eRk_le_encard _).trans hJcard)
    rw [hcard] at this
    exact_mod_cast this

end TranscendenceDegreeBounds
end Desingularization.SemistableReduction.Charts
