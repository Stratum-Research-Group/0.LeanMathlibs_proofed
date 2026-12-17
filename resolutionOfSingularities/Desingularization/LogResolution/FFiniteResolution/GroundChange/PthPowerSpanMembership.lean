import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairsTrivialNorm
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameValues
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ResidueFieldFiniteOverGauss
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaloisIsometricExtension
import Desingularization.LogResolution.FFiniteResolution.GroundChange.BigFieldGaussExtension
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

section
variable {p}

private lemma ne_zero_of_isPBasis {R : Type u} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : ι → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (i : ι) : t i ≠ 0 := by
  intro h0
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := by omega
  let I0 : ι → Fin p := fun i' => if i' = i then ⟨1, hp1⟩ else ⟨0, by omega⟩
  let a : (ι → Fin p) → R := fun I => if I = I0 then 1 else 0
  have hmon : (∏ i', t i' ^ (I0 i' : ℕ)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [I0, h0]
  have hrep : (0 : R) = ∑ I, (∏ i', t i' ^ (I i' : ℕ)) * a I ^ p := by
    rw [Finset.sum_eq_single I0]
    · simp [a, hmon]
    · intro I _ hI; simp [a, hI, zero_pow hp0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrep0 : (0 : R) = ∑ I, (∏ i', t i' ^ (I i' : ℕ)) * (0 : (ι → Fin p) → R) I ^ p := by
    simp [zero_pow hp0]
  obtain ⟨b, _, hb⟩ := h 0
  have e1 := hb a hrep
  have e2 := hb 0 hrep0
  have : a I0 = 0 := by rw [e1, ← e2]; rfl
  simp [a] at this

private lemma isOrthonormalPBasis_div_pow {F : Type u} [NormedField F] {j : ℕ} (tK μ : Fin j → F)
    (hμ : ∀ m, μ m ≠ 0) (hn : ∀ m, ‖tK m‖ = ‖μ m‖ ^ p) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK)
    (ho : ∀ (c : (Fin j → Fin p) → F) (J : Fin j → Fin p), ‖monomial p tK J‖ * ‖c J‖ ^ p ≤
      ‖∑ I, monomial p tK I * c I ^ p‖) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a : Fin j => tK a / μ a ^ p) := by
  set ν : (Fin j → Fin p) → F := fun I => ∏ m, μ m ^ (I m : ℕ) with hν
  have hν0 : ∀ I, ν I ≠ 0 := fun I => Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ (hμ m)
  have hmon : ∀ I : Fin j → Fin p, (∏ m, (tK m / μ m ^ p) ^ (I m : ℕ)) = monomial p tK I / ν I ^ p := by
    intro I
    rw [hν, monomial, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p]
  have hterm : ∀ (I : Fin j → Fin p) (c : F), (∏ m, (tK m / μ m ^ p) ^ (I m : ℕ)) * c ^ p =
      monomial p tK I * (c / ν I) ^ p := by
    intro I c
    rw [hmon, div_pow]
    field_simp [pow_ne_zero p (hν0 I)]
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨c, hc, -⟩ := hpb x
    refine ⟨fun I => ν I * c I, ?_⟩
    rw [hc]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hterm, mul_div_cancel_left₀ _ (hν0 I)]
    rfl
  · have h1 := ho (fun I => a I / ν I) J
    have hS : (∑ I, monomial p tK I * (a I / ν I) ^ p) = ∑ I, (∏ m, (tK m / μ m ^ p) ^ (I m : ℕ)) * a I ^ p :=
      Finset.sum_congr rfl fun I _ => (hterm I (a I)).symm
    rw [hS] at h1
    have hnm : ‖monomial p tK J‖ = ‖ν J‖ ^ p := by
      rw [monomial, hν, norm_prod, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [norm_pow, norm_pow, hn, ← pow_mul, ← pow_mul, mul_comm]
    rw [hnm, norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero p (norm_ne_zero_iff.2 (hν0 J)))] at h1
    exact h1
  · rw [norm_div, norm_pow, hn]
    exact (div_self (pow_ne_zero p (norm_ne_zero_iff.2 (hμ m)))).le

end

section
variable {p}
private lemma isOrthonormalPBasis_div_pow_cast {F : Type u} [NormedField F] {j' j : ℕ} (hjj : j' = j) (tK μ : Fin j → F)
    (hμ : ∀ m, μ m ≠ 0) (hn : ∀ m, ‖tK m‖ = ‖μ m‖ ^ p) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK)
    (ho : ∀ (c : (Fin j → Fin p) → F) (J : Fin j → Fin p), ‖monomial p tK J‖ * ‖c J‖ ^ p ≤
      ‖∑ I, monomial p tK I * c I ^ p‖) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a : Fin j' => tK (Fin.cast hjj a) / μ (Fin.cast hjj a) ^ p) := by
  subst hjj
  simpa using isOrthonormalPBasis_div_pow tK μ hμ hn hpb ho

end

theorem existsScaledOrthonormalPBasis [CharP k p] : ExistsScaledOrthonormalPBasis k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hjs F Δ
  have hOrthonormalCoords := existsOrthonormalPBasisCoordinates k p K P v G η n t s e' j hj hη hFr hsj Y hjs
  obtain ⟨z0, -, -, hlam, hT⟩ := hOrthonormalCoords
  have hlK : ∀ m, Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) ∈ Y.T.K' := fun m => Y.T.le₁ (hlam m).1
  have htK : ∀ m, η (t (Fin.castLE hj m)) ∈ Y.T.K' := fun m => by
    rw [(hlam m).2.2]
    exact Y.T.K'.mul_mem (hlK m) (Y.T.K'.add_mem Y.T.K'.one_mem (z0 m).2)
  let tK : Fin j → Y.T.K' := fun m => ⟨_, htK m⟩
  obtain ⟨hpb, horth⟩ := hT tK (fun _ => rfl)
  have hperf : ∀ m, ∃ μ ∈ Y.T.P₀, μ ^ p = Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) :=
    fun m => Y.T.P₀_perf _ (hlam m).1
  choose μP hμP hμp using hperf
  let μ : Fin j → Y.T.K' := fun m => ⟨μP m, Y.T.le₁ (hμP m)⟩
  have ht0 : ∀ m, t (Fin.castLE hj m) ≠ 0 := fun m => ne_zero_of_isPBasis hFr.pb _
  have hμ0 : ∀ m, μ m ≠ 0 := by
    intro m h0
    have h1 : (μ m : P) = 0 := by rw [h0]; rfl
    have h2 : Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) = 0 := by
      rw [← hμp m]; show (μ m : P) ^ p = 0; rw [h1, zero_pow (Fact.out : p.Prime).ne_zero]
    exact ht0 m ((_root_.map_eq_zero _).1 ((_root_.map_eq_zero _).1 h2))
  have hn : ∀ m, ‖tK m‖ = ‖μ m‖ ^ p := by
    intro m
    show ‖η (t (Fin.castLE hj m))‖ = ‖(μP m)‖ ^ p
    rw [← norm_pow, hμp m, (hlam m).2.1]
  have hO := isOrthonormalPBasis_div_pow_cast Δ.ej tK μ hμ0 hn hpb horth
  have htb : ∀ a : Fin Δ.Fr.j, (tK (Fin.cast Δ.ej a) : P) = η (Y.T.tb (Fin.cast (by rw [Δ.ej, Y.T.l_eqj]) a)) :=
    fun a => by
      have h := Y.tb_eq (Fin.cast Δ.ej a)
      show (η (t (Fin.castLE hj (Fin.cast Δ.ej a))) : P) = _
      rw [← h]; rfl
  refine ⟨_, fun a => tK (Fin.cast Δ.ej a), fun a => μ (Fin.cast Δ.ej a) ^ p, hO, htb, fun a => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Δ.P_eq]
    show (μP (Fin.cast Δ.ej a)) ^ p ∈ Y.T.P₀
    rw [hμp]; exact (hlam _).1
  · exact pow_ne_zero _ (hμ0 _)
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ (hμ0 _))]
  · intro i
    refine ⟨Fin.cast Δ.ej.symm (Fin.cast Δ.nt_eq i), Subtype.ext ?_⟩
    rw [htb]
    have hc : ∀ (h1 : Δ.Fr.j = Y.T.l) (h2 : Δ.Fr.nt = Y.T.l),
        Fin.cast h1 (Fin.cast Δ.ej.symm (Fin.cast Δ.nt_eq i)) = Fin.cast h2 i := fun _ _ => Fin.ext rfl
    rw [hc _ (by rw [Δ.nt_eq, Y.T.l_eqj])]
    obtain ⟨a0, ha0, hh0⟩ := F.one
    have hl0 : Fin.cast Δ.em ⟨0, Δ.Fr.m_pos⟩ = a0 := Fin.ext (by simp [ha0])
    rw [Δ.a_eq, hl0, ← Δ.t_idx i]
    rw [F.a_eq, Finset.sum_eq_single a0]
    · rw [hh0, map_one, mul_one]
    · intro l _ hl
      have hl' : Fin.cast Δ.em (Fin.cast Δ.em.symm l) = l := Fin.ext rfl
      rw [← hl', ← Δ.a_eq, Δ.Fr.t_row _ _ (by
        intro h; apply hl; exact Fin.ext (by simp only [Fin.val_cast] at h; rw [h, ha0])), ZeroMemClass.coe_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

def IsPIndependentOfEqLength : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ j _} s _ Y => j = s →
  ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall →
    IsPIndependentOverRestrictedValues p Δ.Fr Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l))

section
open Desingularization.LogResolution.PBasisDegree.PDegree

theorem isPIndependentOfEqLength_of_isPBasisOfOrthonormal [CharP k p] (hPBasisOfOrthonormal : IsPBasisOfOrthonormal.{u} p) : IsPIndependentOfEqLength k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hjs F Δ hO
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hKc : IsClosed (Y.T.K' : Set P) :=
    (completeSpace_coe_iff_isComplete.mp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph)).isClosed
  have hpb := FrameEvaluation.isPBasis_sum_elim_evalTransitionPoly F Δ hFr.pb
  have hxtb : ∀ i, η.toRingHom (Y.T.tb i) ∈ Y.T.K' := fun i => Y.T.B₀_le _ (by
    rw [Y.T.B0_eq]; exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  let D : DenseModelData p Y.T.K' K :=
    { kst := Y.T.an.kst, e0 := Y.T.an.e0, e'' := Y.T.an.e'', s0 := Y.T.an.s0, ss := Y.T.an.ss,
      pbst := Y.T.an.pbst, fg := Y.T.an.fin, l := Y.T.l, m := Δ.Fr.mτ, tb := Y.T.tb, y := FrameEvaluation.evalTransitionPoly F Δ,
      pb := hpb, s0_tb := Y.T.s0_mem, x := η.toRingHom, x_tb := hxtb, al := Y.T.K'.subtype.comp Y.T.an.al,
      al_mem := fun c => (Y.T.an.al c).2, al_le := Y.T.an.al_le, al_s0 := Y.T.an.al_s0, ρ0 := Y.T.an.ρ0,
      ρ0_lt := Y.T.an.ρ0_lt, al_lnk := Y.T.an.al_lnk }
  have hsub : Subring.closure ((Y.T.K' : Set P) ∪ Set.range η) ≤
      (Subfield.closure ((Y.T.K' : Set P) ∪ Set.range D.x)).toSubring :=
    Subring.closure_le.2 fun z hz => Subfield.subset_closure hz
  have hRF : ∀ z ∈ Subring.closure ((Y.T.K' : Set P) ∪ Set.range η), z ∈ D.completedCompositum := fun z hz =>
    subset_closure (hsub hz)
  obtain ⟨w, hwR, hwG⟩ := FrameEvaluation.exists_isGaussVariables_mem_closure Y.T
  have hm : n - j = Δ.Fr.mτ := by have := Δ.mt_eq; omega
  obtain ⟨-, huniq⟩ := hPBasisOfOrthonormal P Y.T.K' hKc K D Δ.Fr.u Δ.Fr.opb
    ⟨fun i => w (Fin.cast hm.symm i), fun i => ⟨hRF _ (hwR _), hwG.1 _⟩, FrameEvaluation.isGaussVariables_cast Y.T.K' hm w hwG⟩
  have hsub' : Subring.closure (Set.range Y.T.K'.subtype ∪ Set.range (fun l => F.x (Fin.cast Δ.em l))) ≤
      (Subfield.closure ((Y.T.K' : Set P) ∪ Set.range D.x)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro z (⟨y, rfl⟩ | ⟨l, rfl⟩)
    · exact Subfield.subset_closure (Or.inl y.2)
    · show F.x (Fin.cast Δ.em l) ∈ Subfield.closure ((Y.T.K' : Set P) ∪ Set.range D.x)
      rw [F.x_eq]
      exact Subfield.sum_mem _ fun a _ => Subfield.mul_mem _ (Subfield.subset_closure (Or.inl (F.A_mem _ _)))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  intro c _ hsum I J
  have hmem : ∀ I J, evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (c I J) ∈ D.completedCompositum := fun I J =>
    closure_mono hsub' (evalFrame_mem_closureAdjoinRange _ _ (c I J))
  have hev : ∀ b, evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (restrictYZero (Δ.Fr.extraPBasisSeries b)) =
      η (FrameEvaluation.evalTransitionPoly F Δ b) := fun b => FrameEvaluation.evalFrame_eval₂_eq_map_eval₂_generatorValue F Δ (Δ.Fr.Tpol b)
  have h0 := huniq (fun I J => evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (c I J)) hmem (by
    rw [← hsum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [hev]
    rfl)
  exact congrFun (congrFun h0 I) J

end

theorem frameValsAndKernelEqIdeal_of_isPIndependentOfEqLength [CharP k p] (hI : IsPIndependentOfEqLength k p) : FrameValsAndKernelEqIdeal k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hjs F Δ hO
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact ⟨FrameEvaluation.isFrameValues_values F Δ, hI K P v G η n t s e' j hj hη hFr hsj Y hjs F Δ hO,
    fun i => FrameEvaluation.evalFrame_relationsAtZero F Δ i, fun G' hG' => ⟨Δ.normal G' hG', FrameEvaluation.evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit F Δ G'⟩⟩

theorem frameValsAndKernelEqIdeal [CharP k p] : FrameValsAndKernelEqIdeal k p := frameValsAndKernelEqIdeal_of_isPIndependentOfEqLength k p (isPIndependentOfEqLength_of_isPBasisOfOrthonormal k p (isPBasisOfOrthonormal p))

section
variable {p}

namespace PthPowerSpan
variable {E : Type u} [Field E] [CharP E p] {j : ℕ}

variable (p) in
def MemPthPowerSpan (L : Subfield E) (u : Fin j → E) (x : E) : Prop :=
  ∃ c : (Fin j → Fin p) → E, (∀ I, c I ∈ L) ∧ x = ∑ I, monomial p u I * c I ^ p

variable {L : Subfield E} {u : Fin j → E}

lemma memPthPowerSpan_zero : MemPthPowerSpan p L u 0 :=
  ⟨0, fun _ => L.zero_mem, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

lemma memPthPowerSpan_add {x y : E} (hx : MemPthPowerSpan p L u x) (hy : MemPthPowerSpan p L u y) : MemPthPowerSpan p L u (x + y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨c + d, fun I => L.add_mem (hc I) (hd I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char, mul_add]

lemma memPthPowerSpan_pow_mul {x y : E} (hy : y ∈ L) (hx : MemPthPowerSpan p L u x) : MemPthPowerSpan p L u (y ^ p * x) := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun I => y * c I, fun I => L.mul_mem hy (hc I), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

lemma memPthPowerSpan_neg {x : E} (hx : MemPthPowerSpan p L u x) : MemPthPowerSpan p L u (-x) := by
  have := memPthPowerSpan_pow_mul (L.neg_mem L.one_mem) hx
  rwa [neg_one_pow_char, neg_one_mul] at this

lemma memPthPowerSpan_sum {β : Type*} (s : Finset β) (f : β → E) (hf : ∀ b ∈ s, MemPthPowerSpan p L u (f b)) : MemPthPowerSpan p L u (∑ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (memPthPowerSpan_zero : MemPthPowerSpan p L u 0)
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact memPthPowerSpan_add (hf b (Finset.mem_insert_self _ _)) (ih fun b' hb' => hf b' (Finset.mem_insert_of_mem hb'))

lemma memPthPowerSpan_monomial (I : Fin j → Fin p) : MemPthPowerSpan p L u (monomial p u I) := by
  classical
  refine ⟨fun J => if J = I then 1 else 0, fun J => by dsimp only; split_ifs <;> simp [L.one_mem, L.zero_mem], ?_⟩
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ; simp [hJ, zero_pow (Fact.out : p.Prime).ne_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma memPthPowerSpan_monomial_mul (hu : ∀ a, u a ∈ L) (I J : Fin j → Fin p) : MemPthPowerSpan p L u (monomial p u I * monomial p u J) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let R : Fin j → Fin p := fun a => ⟨((I a : ℕ) + J a) % p, Nat.mod_lt _ hp0⟩
  have he : monomial p u I * monomial p u J = (∏ a, u a ^ (((I a : ℕ) + J a) / p)) ^ p * monomial p u R := by
    simp only [monomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    show (I a : ℕ) + J a = (((I a : ℕ) + J a) / p) * p + ((I a : ℕ) + J a) % p
    rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  rw [he]
  exact memPthPowerSpan_pow_mul (L.prod_mem fun a _ => L.pow_mem (hu a) _) (memPthPowerSpan_monomial R)

lemma memPthPowerSpan_mul (hu : ∀ a, u a ∈ L) {x y : E} (hx : MemPthPowerSpan p L u x) (hy : MemPthPowerSpan p L u y) : MemPthPowerSpan p L u (x * y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine memPthPowerSpan_sum _ _ fun I _ => memPthPowerSpan_sum _ _ fun J _ => ?_
  have : monomial p u I * c I ^ p * (monomial p u J * d J ^ p) = (c I * d J) ^ p * (monomial p u I * monomial p u J) := by ring
  rw [this]
  exact memPthPowerSpan_pow_mul (L.mul_mem (hc I) (hd J)) (memPthPowerSpan_monomial_mul hu I J)

lemma memPthPowerSpan_one : MemPthPowerSpan p L u 1 := by
  have := memPthPowerSpan_monomial (L := L) (u := u) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)
  simpa [monomial] using this

lemma memPthPowerSpan_pow (hu : ∀ a, u a ∈ L) {x : E} (hx : MemPthPowerSpan p L u x) (n : ℕ) : MemPthPowerSpan p L u (x ^ n) := by
  induction n with
  | zero => simpa using (memPthPowerSpan_one : MemPthPowerSpan p L u 1)
  | succ n ih => rw [pow_succ]; exact memPthPowerSpan_mul hu ih hx

lemma memPthPowerSpan_inv (hu : ∀ a, u a ∈ L) {x : E} (hxL : x ∈ L) (hx : MemPthPowerSpan p L u x) : MemPthPowerSpan p L u x⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact memPthPowerSpan_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have he : x⁻¹ = x⁻¹ ^ p * x ^ (p - 1) := by
    have : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp1]
    rw [inv_pow, this]; field_simp
  rw [he]
  exact memPthPowerSpan_pow_mul (L.inv_mem hxL) (memPthPowerSpan_pow hu hx _)

lemma memPthPowerSpan_of_mem_closure (S : Set E) (hu : ∀ a, u a ∈ Subfield.closure S) (hS : ∀ y ∈ S, MemPthPowerSpan p (Subfield.closure S) u y)
    {x : E} (hx : x ∈ Subfield.closure S) : MemPthPowerSpan p (Subfield.closure S) u x := by
  induction hx using Subfield.closure_induction with
  | mem y hy => exact hS y hy
  | one => exact memPthPowerSpan_one
  | add x y _ _ h1 h2 => exact memPthPowerSpan_add h1 h2
  | neg x _ h => exact memPthPowerSpan_neg h
  | inv x hx h => exact memPthPowerSpan_inv hu hx h
  | mul x y _ _ h1 h2 => exact memPthPowerSpan_mul hu h1 h2

lemma memPthPowerSpan_prod (hu : ∀ a, u a ∈ L) {β : Type*} (s : Finset β) (f : β → E) (hf : ∀ b ∈ s, MemPthPowerSpan p L u (f b)) :
    MemPthPowerSpan p L u (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (memPthPowerSpan_one : MemPthPowerSpan p L u 1)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact memPthPowerSpan_mul hu (hf b (Finset.mem_insert_self _ _)) (ih fun b' hb' => hf b' (Finset.mem_insert_of_mem hb'))

lemma memPthPowerSpan_self_apply (a : Fin j) : MemPthPowerSpan p L u (u a) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let I : Fin j → Fin p := fun m => if m = a then ⟨1, hp1⟩ else ⟨0, by omega⟩
  have : monomial p u I = u a := by
    rw [monomial, Finset.prod_eq_single a]
    · simp [I]
    · intro b _ hb; simp [I, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← this]; exact memPthPowerSpan_monomial I

lemma coeff_mem_closure_of_mem_closure {E : Type u} [NormedField E] [CharP E p] (u : Fin j → E)
    (ho : ∀ (c : (Fin j → Fin p) → E) J, ‖c J‖ ^ p ≤ ‖∑ I, monomial p u I * c I ^ p‖)
    (L : Subfield E) (hL : ∀ y ∈ L, MemPthPowerSpan p L u y) {x : E} (hx : x ∈ closure (L : Set E))
    (c : (Fin j → Fin p) → E) (hc : x = ∑ I, monomial p u I * c I ^ p) (J : Fin j → Fin p) :
    c J ∈ closure (L : Set E) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hyL, hxy⟩ := Metric.mem_closure_iff.1 hx (ε ^ p) (pow_pos hε p)
  obtain ⟨d, hd, hyd⟩ := hL y hyL
  refine ⟨d J, hd J, ?_⟩
  have hsub : x - y = ∑ I, monomial p u I * (c I - d I) ^ p := by
    rw [hc, hyd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sub_pow_char, mul_sub]
  have h := ho (fun I => c I - d I) J
  rw [← hsub] at h
  rw [dist_eq_norm] at hxy ⊢
  exact lt_of_pow_lt_pow_left₀ p hε.le (lt_of_le_of_lt h hxy)

end PthPowerSpan

section
omit [Fact p.Prime] in
private lemma norm_eq_of_gaussNorm {P : Type u} [NormedField P] (K' : Subfield P) (Y a : P)
    (h : ∀ (m : ℕ) (g : Fin m → K'), ‖∑ i, (g i : P) * Y ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ‖a‖ ^ (i : ℕ)) :
    ‖Y‖ = ‖a‖ := by
  have := h 2 fun i => if (i : ℕ) = 1 then 1 else 0
  rw [Fin.sum_univ_two] at this
  simp only [Fin.val_zero, Fin.val_one, zero_ne_one, if_false, if_true, OneMemClass.coe_one,
    ZeroMemClass.coe_zero, zero_mul, one_mul, pow_one, zero_add] at this
  rw [this]
  have hbdd : BddAbove (Set.range fun i : Fin 2 =>
      ‖(((if (i : ℕ) = 1 then 1 else 0 : K')) : P)‖ * ‖a‖ ^ (i : ℕ)) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · simp
    · simp
  · refine le_trans (le_of_eq ?_) (le_ciSup hbdd 1)
    simp
end

variable (p) in
theorem existsGaussVariable : ExistsGaussVariable k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y
  obtain ⟨a, haP0, ha⟩ := Y.T.P₀_onto (1 / 2) (by norm_num)
  have hK : Cardinal.mk Y.T.K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset Y.T.le₂) Y.T.small.1
  obtain ⟨T, hT⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial.exists_norm_sum_mul_pow_eq_iSup Y.T.K' hK Y.T.small.2 a (Y.T.le₁ haP0)
  have hTn : ‖T‖ = 1 / 2 := (norm_eq_of_gaussNorm Y.T.K' T a hT).trans ha
  refine ⟨T, by rw [hTn]; norm_num, by rw [hTn]; norm_num, fun m g => ?_⟩
  rw [hT m g, hTn, ha]

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan in
variable (p) in
theorem triviallyNormedHasOrthonormalPBasis [CharP k p] : TriviallyNormedHasOrthonormalPBasis k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y he' hjs B hB hB1
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.T.K' p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff P p x, ← map_natCast Y.T.K'.subtype x]
    exact (map_eq_zero_iff _ Y.T.K'.subtype_injective).symm⟩
  have hOrthonormalCoords := existsOrthonormalPBasisCoordinates k p K P v G η n t s e' j hj hη hFr hsj Y hjs
  obtain ⟨z0, -, -, hlam, hT⟩ := hOrthonormalCoords
  have hlK : ∀ m, Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) ∈ Y.T.K' := fun m => Y.T.le₁ (hlam m).1
  have htK : ∀ m, η (t (Fin.castLE hj m)) ∈ Y.T.K' := fun m => by
    rw [(hlam m).2.2]
    exact Y.T.K'.mul_mem (hlK m) (Y.T.K'.add_mem Y.T.K'.one_mem (z0 m).2)
  let tK : Fin j → Y.T.K' := fun m => ⟨_, htK m⟩
  obtain ⟨hpb, horth⟩ := hT tK (fun _ => rfl)
  have hkap := kappaImage_subset_coeffField k p K P v G η n t s e' j hj hη hFr hsj Y he' hjs
  obtain ⟨e0, d0, r, he0, hsl, hsn, hsI, -⟩ := hFr.lay
  have hGe : G.e ≤ j := by omega
  have hsK : ∀ i : Fin G.e, ((tK ⟨i, by omega⟩ : Y.T.K') : P) = η (G.s i : K) := by
    intro i
    rw [hsI i, if_pos (by omega)]
    show η (t (Fin.castLE hj ⟨i, _⟩)) = η (extendByZero t i)
    unfold extendByZero
    rw [dif_pos (by omega)]
    rfl
  set S : Set Y.T.K' := {y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
    {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))} with hSdef
  have htL : ∀ a, tK a ∈ Subfield.closure S := by
    intro a
    apply Subfield.subset_closure
    by_cases ha : (a : ℕ) < G.e
    · left
      refine ⟨G.s ⟨a, ha⟩, (G.s _).2, ?_⟩
      rw [← hsK ⟨a, ha⟩]
    · right
      exact ⟨a, by omega, by omega, rfl⟩
  have hSp : ∀ y ∈ S, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.MemPthPowerSpan p (Subfield.closure S) tK y := by
    rintro y (⟨x, hx, hyx⟩ | ⟨i, -, -, hyi⟩)
    · obtain ⟨a, ha, -⟩ := G.pb ⟨x, hx⟩
      have hxK : x = ∑ I, (∏ i, (G.s i : K) ^ (I i : ℕ)) * (a I : K) ^ p := by
        have := congrArg (fun w : G.kap => (w : K)) ha
        simpa using this
      let aK : (Fin G.e → Fin p) → Y.T.K' := fun I => ⟨η (a I : K), hkap _ (a I).2⟩
      have hy : y = ∑ I, (∏ i : Fin G.e, tK ⟨i, by omega⟩ ^ (I i : ℕ)) * aK I ^ p := by
        apply Subtype.ext
        rw [hyx, hxK]
        push_cast
        simp only [map_sum, map_mul, map_prod, map_pow, hsK]
        rfl
      rw [hy]
      refine Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.memPthPowerSpan_sum _ _ fun I _ => ?_
      rw [mul_comm]
      refine Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.memPthPowerSpan_pow_mul (Subfield.subset_closure (Or.inl ⟨a I, (a I).2, rfl⟩)) ?_
      exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.memPthPowerSpan_prod htL _ _ fun i _ => Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.memPthPowerSpan_pow htL (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.memPthPowerSpan_self_apply _) _
    · have : y = tK i := Subtype.ext hyi
      rw [this]; exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.memPthPowerSpan_self_apply i
  have hLsp : ∀ y ∈ Subfield.closure S, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.MemPthPowerSpan p (Subfield.closure S) tK y := fun y hy => Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.memPthPowerSpan_of_mem_closure S htL hSp hy
  have hClosureSubsetB : ∀ y ∈ Subfield.closure S, y ∈ B := fun y hy => by
    rw [← SetLike.mem_coe, hB]; exact subset_closure hy
  have htB : ∀ a, tK a ∈ B := fun a => hClosureSubsetB _ (htL a)
  have ht1 : ∀ a, ‖tK a‖ = 1 := fun a => hB1 _ (htB a) (ne_zero_of_isPBasis hpb a)
  have hmon1 : ∀ J : Fin j → Fin p, ‖monomial p tK J‖ = 1 := by
    intro J; simp [monomial, norm_prod, norm_pow, ht1]
  have ho : ∀ (c : (Fin j → Fin p) → Y.T.K') J, ‖c J‖ ^ p ≤ ‖∑ I, monomial p tK I * c I ^ p‖ := fun c J => by
    simpa [hmon1] using horth c J
  refine ⟨j, fun a => ⟨tK a, htB a⟩, fun f => ?_, fun x => ?_, fun c J => ⟨ho c J, fun m => (ht1 m).le⟩⟩
  · obtain ⟨c, hc, huniq⟩ := hpb (f : Y.T.K')
    have hfB : (f : Y.T.K') ∈ closure ((Subfield.closure S : Subfield Y.T.K') : Set Y.T.K') := by
      rw [← hB]; exact f.2
    have hcB : ∀ I, c I ∈ B := fun I => by
      rw [← SetLike.mem_coe, hB]; exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PthPowerSpan.coeff_mem_closure_of_mem_closure tK ho _ hLsp hfB c hc I
    refine ⟨fun I => ⟨c I, hcB I⟩, ?_, ?_⟩
    · apply Subtype.ext
      rw [hc]; push_cast; rfl
    · intro a ha
      funext I; apply Subtype.ext
      have h1 := congrArg (fun w : B => (w : Y.T.K')) ha
      push_cast at h1
      exact congrFun (huniq (fun I => (a I : Y.T.K')) h1) I
  · obtain ⟨c, hc, -⟩ := hpb x; exact ⟨c, hc⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
