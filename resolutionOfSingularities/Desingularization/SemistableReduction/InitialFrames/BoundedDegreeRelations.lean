import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis MvPolynomial

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

def baseAdjoinField (T : TangentSetting p η n n' j) {r : ℕ} (b : Fin r → T.K') : Subfield P :=
  Subfield.closure (η '' T.B₀ ∪ Set.range fun s => (b s : P))

theorem baseAdjoinField_le (T : TangentSetting p η n n' j) {r : ℕ} (b : Fin r → T.K') : baseAdjoinField T b ≤ T.K' := by
  refine Subfield.closure_le.mpr ?_
  rintro _ (⟨h, hh, rfl⟩ | ⟨s, rfl⟩)
  · exact T.B₀_le h hh
  · exact (b s).2

def boundedDegreeRelations (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T) {r : ℕ} (b : Fin r → T.K') :
    Set (MvPolynomial (Fin F.M) T.K') :=
  {G | (∀ α, G.coeff α ∈ (baseAdjoinField T b).comap T.K'.subtype) ∧ G.totalDegree ≤ F.N ∧
    MvPolynomial.eval₂ T.K'.subtype (fun l => η (F.h l)) G = 0}

noncomputable def triangularFrame (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T) {r : ℕ} (b : Fin r → T.K') :
    UnipotentFrames.TriangularFrame p T.K' where
  P := T.P₀.comap T.K'.subtype
  perf := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := T.P₀_perf x (Subfield.mem_comap.mp hx)
    refine ⟨⟨y, T.le₁ hy⟩, Subfield.mem_comap.mpr hy, ?_⟩
    apply Subtype.ext
    simpa using hyx
  onto := by
    intro ρ hρ
    obtain ⟨x, hx, hxn⟩ := T.P₀_onto ρ hρ
    exact ⟨⟨x, T.le₁ hx⟩, Subfield.mem_comap.mpr hx, hxn⟩
  j := j
  u := T.u
  opb := T.opb
  B := (baseAdjoinField T b).comap T.K'.subtype
  m := F.M
  M := fun a l => ⟨F.A a l, F.A_mem a l⟩
  diag := fun a => ⟨Subfield.mem_comap.mpr (F.diag a).1,
    fun h => (F.diag a).2 (congrArg Subtype.val h)⟩
  tri := fun a l hal => Subtype.ext (F.tri a l hal)
  I := boundedDegreeRelations T F b
  rat := fun _ hG α => hG.1 α
  deg := ⟨F.N, fun _ hG => hG.2.1⟩

theorem totalDegree_le_and_eval₂_eq_zero_of_mem_span (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T) {r : ℕ} (b : Fin r → T.K')
    (G : MvPolynomial (Fin F.M) T.K') (hG : G ∈ Submodule.span T.K' (boundedDegreeRelations T F b)) :
    G.totalDegree ≤ F.N ∧ MvPolynomial.eval₂ T.K'.subtype (fun l => η (F.h l)) G = 0 := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact ⟨hx.2.1, hx.2.2⟩
  | zero => simp
  | add x y _ _ hx hy =>
    exact ⟨(totalDegree_add x y).trans (max_le hx.1 hy.1), by rw [eval₂_add, hx.2, hy.2, add_zero]⟩
  | smul c x _ hx =>
    refine ⟨(totalDegree_smul_le c x).trans hx.1, ?_⟩
    rw [smul_eq_C_mul, eval₂_mul, hx.2, mul_zero]

theorem mem_span_boundedDegreeRelations_of_eval₂_eq_zero (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T) {r : ℕ} (b : Fin r → T.K') (hb : IsSeparableRelationGenerators T b)
    (G : MvPolynomial (Fin F.M) T.K') (hdeg : G.totalDegree ≤ F.N)
    (hev : MvPolynomial.eval₂ T.K'.subtype (fun l => η (F.h l)) G = 0) :
    G ∈ Submodule.span T.K' (boundedDegreeRelations T F b) := by
  classical
  let e := G.support.equivFin
  let α : Fin G.support.card → (Fin F.M →₀ ℕ) := fun i => (e.symm i : Fin F.M →₀ ℕ)
  have hα : ∀ i, α i ∈ G.support := fun i => (e.symm i).2
  have hsum : ∀ {X : Type u} [AddCommMonoid X] (f : (Fin F.M →₀ ℕ) → X),
      ∑ i, f (α i) = ∑ v ∈ G.support, f v := by
    intro X _ f
    rw [e.symm.sum_comp (fun x : G.support => f x)]
    exact Finset.sum_coe_sort _ _
  let g : Fin G.support.card → K := fun i => (α i).prod fun l m => F.h l ^ m
  have hηg : ∀ i, η (g i) = (α i).prod fun l m => η (F.h l) ^ m := by
    intro i
    simp only [g, map_finsuppProd, map_pow]
  let c : Fin G.support.card → P := fun i => ((G.coeff (α i) : T.K') : P)
  have hrel : ∑ i, c i * η (g i) = 0 := by
    conv_lhs at hev => rw [G.as_sum]
    rw [eval₂_sum] at hev
    simp_rw [eval₂_monomial] at hev
    rw [← hsum] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hηg]
    rfl
  obtain ⟨e', a, d, ha, hd, hdrel, hc⟩ := hb.rel _ g c (fun i => (G.coeff (α i)).2) hrel
  let Gl : Fin e' → MvPolynomial (Fin F.M) T.K' := fun l =>
    ∑ i, monomial (α i) (⟨d l i, baseAdjoinField_le T b (hd l i)⟩ : T.K')
  have hGl : ∀ l, Gl l ∈ boundedDegreeRelations T F b := by
    intro l
    refine ⟨fun β => ?_, ?_, ?_⟩
    · simp only [Gl, coeff_sum, coeff_monomial]
      refine Subfield.sum_mem _ fun i _ => ?_
      split_ifs
      · exact hd l i
      · exact zero_mem _
    · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
        (totalDegree_monomial_le _ _).trans ((le_totalDegree (hα i)).trans hdeg))
    · simp only [Gl, eval₂_sum, eval₂_monomial]
      rw [← hdrel l]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hηg]
      rfl
  have hG : G = ∑ l, (⟨a l, ha l⟩ : T.K') • Gl l := by
    calc G = ∑ v ∈ G.support, monomial v (G.coeff v) := G.as_sum
      _ = ∑ i, monomial (α i) (G.coeff (α i)) := (hsum _).symm
      _ = ∑ i, ∑ l, monomial (α i) ((⟨a l, ha l⟩ : T.K') * ⟨d l i, baseAdjoinField_le T b (hd l i)⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_sum]
        congr 1
        apply Subtype.ext
        show c i = _
        rw [hc i]
        push_cast
        rfl
      _ = ∑ l, (⟨a l, ha l⟩ : T.K') • Gl l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Gl, Finset.smul_sum, smul_monomial, smul_eq_mul]
  rw [hG]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hGl l))

theorem nonempty_framedDatum_of_isSeparableRelationGenerators {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T)
    {r : ℕ} (b : Fin r → T.K') (hb : IsSeparableRelationGenerators T b) : Nonempty (FramedDatum F) :=
  ⟨{ Fr := triangularFrame T F b
     em := rfl
     ej := rfl
     P_eq := fun _ => Iff.rfl
     u_eq := fun _ => rfl
     M_eq := fun _ _ => rfl
     I_eq := fun G => ⟨totalDegree_le_and_eval₂_eq_zero_of_mem_span T F b G, fun h => mem_span_boundedDegreeRelations_of_eval₂_eq_zero T F b hb G h.1 h.2⟩
     r := r
     b := b
     B_eq := fun _ => Iff.rfl
     b_sep := hb.sep }⟩

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
