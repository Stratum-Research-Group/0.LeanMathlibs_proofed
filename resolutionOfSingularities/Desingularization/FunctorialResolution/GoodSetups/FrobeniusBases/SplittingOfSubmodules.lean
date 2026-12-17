import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.GenericFreeness.GenericFreeness
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJets.AdaptedJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusBases
namespace Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.SplittingOfSubmodules
universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.IsFrobeniusBasisMod (IS : Ideal A) (y : A) (m q : ℕ) (P : Submodule A K) {ιb : Type} [Fintype ιb] (b : ιb → K) : Prop :=
  (∀ i, b i ∈ P) ∧ (∀ a : ιb → A, ∑ i, a i ^ q • b i ∈ IS ^ m • P → ∀ i, a i ∈ IS) ∧
  (∀ x ∈ P, ∃ (t : ℕ) (a : ιb → A), (y ^ t) ^ q • x - ∑ i, a i ^ q • b i ∈ IS ^ m • P)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.exists_frobeniusBasisMod (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra k A] [Algebra.FiniteType k A] (IS : Ideal A) (e m : ℕ) (hP : IS.IsPrime) (hm : m ≤ p ^ e)
    {T : Type} (P : T → Submodule A K) (hM : ∀ t, (P t).FG) (S : Finset T) :
    ∃ y : A, y ∉ IS ∧ ∀ ν ∈ S, ∃ (r : ℕ) (b : Fin r → K), _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.IsFrobeniusBasisMod IS y m (p ^ e) (P ν) b := by
  classical
  have hq : IS ^ (p ^ e) ≤ IS ^ m := Ideal.pow_le_pow_right hm
  let φ : A ⧸ IS →+* A ⧸ IS ^ m := Ideal.Quotient.lift IS
    ((Ideal.Quotient.mk (IS ^ m)).comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.frobeniusPowHom k p A e)) (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hq (Ideal.pow_mem_pow ha _))
  have hφ : ∀ a : A, φ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a ^ (p ^ e)) := fun a => rfl
  let : Algebra (A ⧸ IS) (A ⧸ IS ^ m) := φ.toAlgebra
  have hint : Algebra.IsIntegral (A ⧸ IS) (A ⧸ IS ^ m) := ⟨fun z => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Polynomial.X ^ (p ^ e) - Polynomial.C (Ideal.Quotient.mk IS a),
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, RingHom.algebraMap_toAlgebra,
      hφ, map_pow, sub_self]⟩
  have hft : Algebra.FiniteType (A ⧸ IS) (A ⧸ IS ^ m) := by
    obtain ⟨s, hs⟩ := (‹Algebra.FiniteType k A›).out
    refine ⟨⟨s.image (Ideal.Quotient.mk (IS ^ m)), ?_⟩⟩
    rw [eq_top_iff]
    rintro z -
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ Algebra.adjoin k (s : Set A) := hs ▸ Algebra.mem_top
    rw [Finset.coe_image]
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap c =>
      obtain ⟨d, rfl⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_root_of_perfectField k p e c
      have : Ideal.Quotient.mk (IS ^ m) (algebraMap k A (d ^ (p ^ e))) =
          algebraMap (A ⧸ IS) (A ⧸ IS ^ m) (Ideal.Quotient.mk IS (algebraMap k A d)) := by
        rw [RingHom.algebraMap_toAlgebra, hφ, map_pow]
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hfin : Module.Finite (A ⧸ IS) (A ⧸ IS ^ m) := Algebra.IsIntegral.finite
  have hGF : ∀ ν, ∃ f : A ⧸ IS, f ≠ 0 ∧ ∀ y : A, f ∣ Ideal.Quotient.mk IS y → Ideal.Quotient.mk IS y ≠ 0 →
      ∃ (r : ℕ) (b : Fin r → K), _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.IsFrobeniusBasisMod IS y m (p ^ e) (P ν) b := by
    intro ν
    have : Module.Finite A (P ν) := Module.Finite.iff_fg.mpr (hM ν)
    have : Module.Finite (A ⧸ IS ^ m) (P ν ⧸ (IS ^ m • (⊤ : Submodule A (P ν)))) :=
      Module.Finite.of_restrictScalars_finite A _ _
    let : Module (A ⧸ IS) (P ν ⧸ (IS ^ m • (⊤ : Submodule A (P ν)))) :=
      Module.compHom _ (algebraMap (A ⧸ IS) (A ⧸ IS ^ m))
    have : IsScalarTower (A ⧸ IS) (A ⧸ IS ^ m) (P ν ⧸ (IS ^ m • (⊤ : Submodule A (P ν)))) :=
      ⟨fun r b n => by
        show (algebraMap (A ⧸ IS) (A ⧸ IS ^ m) r * b) • n = algebraMap _ (A ⧸ IS ^ m) r • (b • n)
        rw [mul_smul]⟩
    have : Module.Finite (A ⧸ IS) (P ν ⧸ (IS ^ m • (⊤ : Submodule A (P ν)))) :=
      Module.Finite.trans (A ⧸ IS ^ m) _
    obtain ⟨f, hf0, hf⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.GenericFreeness.isGenericallyFree_of_finite (R := A ⧸ IS)
      (P ν ⧸ (IS ^ m • (⊤ : Submodule A (P ν))))
    refine ⟨f, hf0, fun y hy hy0 => ?_⟩
    obtain ⟨r, b, hind, hspan⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_basis_after_inverting _ hy0 (hf _ hy)
    choose bb hbb using fun i => Submodule.Quotient.mk_surjective _ (b i)
    have hsm : ∀ (a : A) (z : P ν), (Ideal.Quotient.mk IS a) •
        (Submodule.Quotient.mk z : P ν ⧸ (IS ^ m • (⊤ : Submodule A (P ν)))) =
        Submodule.Quotient.mk (a ^ (p ^ e) • z) := fun a z => rfl
    refine ⟨r, fun i => (bb i : K), fun i => (bb i).2, ?_, ?_⟩
    · intro a ha i
      have : ∑ i, (Ideal.Quotient.mk IS (a i)) • b i = 0 := by
        simp_rw [← hbb, hsm, ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotient_mk_finset_sum]
        rw [Submodule.Quotient.mk_eq_zero, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_smul_top_iff_coe_mem_smul]
        simpa using ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hind _ this i)
    · intro x hx
      obtain ⟨t, c, htc⟩ := hspan (Submodule.Quotient.mk ⟨x, hx⟩)
      choose a ha using fun i => Ideal.Quotient.mk_surjective (c i)
      refine ⟨t, a, ?_⟩
      rw [← map_pow, hsm] at htc
      simp_rw [← ha, ← hbb, hsm, ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotient_mk_finset_sum, Submodule.Quotient.eq,
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_smul_top_iff_coe_mem_smul] at htc
      simpa using htc
  choose f hf0 hf using hGF
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (∏ ν ∈ S, f ν)
  have hne : Ideal.Quotient.mk IS y ≠ 0 := hy ▸ Finset.prod_ne_zero_iff.mpr fun ν _ => hf0 ν
  refine ⟨y, fun h => hne (Ideal.Quotient.eq_zero_iff_mem.mpr h),
    fun ν hν => hf ν y (hy ▸ Finset.dvd_prod_of_mem f hν) hne⟩

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.eq_of_sum_eq_of_iSupIndep {ι : Type} {N : ι → Submodule A K} (hN : iSupIndep N) (s : Finset ι)
    (u f : s → K) (hu : ∀ a : s, u a ∈ N a) (hf : ∀ a : s, f a ∈ N a) (h : ∑ a, u a = ∑ a, f a) : u = f := by
  classical
  funext a0
  have hd : ∑ a, (u a - f a) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  have h1 : u a0 - f a0 = -∑ a ∈ Finset.univ.erase a0, (u a - f a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)] at hd
    exact eq_neg_of_add_eq_zero_left hd
  have h2 : u a0 - f a0 ∈ ⨆ (j) (_ : j ≠ (a0 : ι)), N j := by
    rw [h1]
    refine neg_mem (Submodule.sum_mem _ fun a ha => ?_)
    have hne : (a : ι) ≠ a0 := fun h' => (Finset.mem_erase.mp ha).1 (Subtype.ext h')
    exact (le_iSup₂ (f := fun j (_ : j ≠ (a0 : ι)) => N j) (a : ι) hne) (sub_mem (hu a) (hf a))
  have h3 := Submodule.disjoint_def.mp (hN (a0 : ι)) _ (sub_mem (hu a0) (hf a0)) h2
  exact sub_eq_zero.mp h3

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.exists_smul_decomposition {ι : Type} (N : ι → Submodule A K) (M : Submodule A K) (s : Finset ι)
    (hsp : ∀ x ∈ M, ∃ f : s → K, (∀ a : s, f a ∈ M ⊓ N a) ∧ x = ∑ a, f a) (I : Ideal A) :
    ∀ z ∈ I • M, ∃ f : s → K, (∀ a : s, f a ∈ I • (M ⊓ N a)) ∧ z = ∑ a, f a := by
  intro z hz
  refine Submodule.smul_induction_on
    (p := fun z => ∃ f : s → K, (∀ a : s, f a ∈ I • (M ⊓ N a)) ∧ z = ∑ a, f a) hz ?_ ?_
  · intro i hi x hx
    obtain ⟨f, hf, rfl⟩ := hsp x hx
    exact ⟨fun a => i • f a, fun a => Submodule.smul_mem_smul hi (hf a), by rw [Finset.smul_sum]⟩
  · rintro z1 z2 ⟨f1, hf1, rfl⟩ ⟨f2, hf2, rfl⟩
    exact ⟨f1 + f2, fun a => add_mem (hf1 a) (hf2 a), by simp only [Pi.add_apply, Finset.sum_add_distrib]⟩

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.exists_finset_decomposition {ι : Type} (N : ι → Submodule A K) (M : Submodule A K) (hMfg : M.FG)
    (hs : ∀ x ∈ M, ∃ (s : Finset ι) (y : ι → K), (∀ a ∈ s, y a ∈ M ∧ y a ∈ N a) ∧ x = ∑ a ∈ s, y a) :
    ∃ s : Finset ι, ∀ x ∈ M, ∃ f : s → K, (∀ a : s, f a ∈ M ⊓ N a) ∧ x = ∑ a, f a := by
  classical
  obtain ⟨G, hG⟩ := hMfg
  have hGM : ∀ g ∈ G, g ∈ M := fun g hg => hG ▸ Submodule.subset_span hg
  choose! t yy hty htsum using fun g (hg : g ∈ G) => hs g (hGM g hg)
  refine ⟨G.biUnion t, fun x hx => ?_⟩
  rw [← hG] at hx
  induction hx using Submodule.span_induction with
  | mem g hg =>
    refine ⟨fun a => if (a : ι) ∈ t g then yy g a else 0, fun a => ?_, ?_⟩
    · beta_reduce
      by_cases h : (a : ι) ∈ t g
      · rw [if_pos h]
        exact Submodule.mem_inf.mpr (hty g hg a h)
      · rw [if_neg h]
        exact zero_mem _
    · have e1 : ∑ a : G.biUnion t, (if (a : ι) ∈ t g then yy g a else 0) =
          ∑ a ∈ G.biUnion t, (if a ∈ t g then yy g a else 0) :=
        Finset.sum_coe_sort (G.biUnion t) (fun a => if a ∈ t g then yy g a else 0)
      rw [e1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (fun a ha => Finset.mem_biUnion.mpr ⟨g, hg, ha⟩)]
      exact htsum g hg
  | zero => exact ⟨0, fun a => zero_mem _, by simp⟩
  | add x1 x2 _ _ h1 h2 =>
    obtain ⟨f1, hf1, rfl⟩ := h1
    obtain ⟨f2, hf2, rfl⟩ := h2
    exact ⟨f1 + f2, fun a => add_mem (hf1 a) (hf2 a), by simp only [Pi.add_apply, Finset.sum_add_distrib]⟩
  | smul c x _ h =>
    obtain ⟨f, hf, rfl⟩ := h
    exact ⟨c • f, fun a => Submodule.smul_mem _ c (hf a), by simp only [Pi.smul_apply, Finset.smul_sum]⟩

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.isFrobeniusBasisMod_sigma {ι : Type} {N : ι → Submodule A K} (hN : iSupIndep N) (IS : Ideal A) (M : Submodule A K)
    (s : Finset ι) (hsp : ∀ x ∈ M, ∃ f : s → K, (∀ a : s, f a ∈ M ⊓ N a) ∧ x = ∑ a, f a)
    (y : A) (m q : ℕ) (r : s → ℕ) (b : (a : s) → Fin (r a) → K)
    (hb : ∀ a : s, _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.IsFrobeniusBasisMod IS y m q (M ⊓ N a) (b a)) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.IsFrobeniusBasisMod IS y m q M (fun z : (Σ a : s, Fin (r a)) => b z.1 z.2) := by
  classical
  refine ⟨fun z => (Submodule.mem_inf.mp ((hb z.1).1 z.2)).1, ?_, ?_⟩
  · intro c hc z
    obtain ⟨f, hf, hfe⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.exists_smul_decomposition N M s hsp (IS ^ m) _ hc
    have hu : ∀ a : s, ∑ i, c ⟨a, i⟩ ^ q • b a i ∈ N a := fun a =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_inf.mp ((hb a).1 i)).2
    have hfN : ∀ a : s, f a ∈ N a := fun a => (Submodule.mem_inf.mp (Submodule.smul_le_right (hf a))).2
    have hsum : ∑ a, ∑ i, c ⟨a, i⟩ ^ q • b a i = ∑ a, f a := by
      rw [← hfe, Fintype.sum_sigma]
    have heq := _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.eq_of_sum_eq_of_iSupIndep hN s (fun a => ∑ i, c ⟨a, i⟩ ^ q • b a i) f hu hfN hsum
    have h1 : ∑ i, c ⟨z.1, i⟩ ^ q • b z.1 i ∈ IS ^ m • (M ⊓ N z.1) := by
      have h0 := congrFun heq z.1
      rw [h0]
      exact hf z.1
    exact (hb z.1).2.1 (fun i => c ⟨z.1, i⟩) h1 z.2
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := hsp x hx
    choose t a hta using fun D : s => (hb D).2.2 (f D) (hf D)
    let T := ∑ D, t D
    have hT : ∀ D : s, t D ≤ T := fun D =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ D)
    have hyT : ∀ D : s, (y ^ (T - t D)) ^ q * (y ^ t D) ^ q = (y ^ T) ^ q := by
      intro D
      rw [← mul_pow, ← pow_add, Nat.sub_add_cancel (hT D)]
    refine ⟨T, fun z => y ^ (T - t z.1) * a z.1 z.2, ?_⟩
    have heq : (y ^ T) ^ q • ∑ D, f D -
        ∑ z : (Σ D : s, Fin (r D)), (y ^ (T - t z.1) * a z.1 z.2) ^ q • b z.1 z.2 =
        ∑ D : s, (y ^ (T - t D)) ^ q • ((y ^ t D) ^ q • f D - ∑ i, a D i ^ q • b D i) := by
      rw [Fintype.sum_sigma, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [smul_sub, smul_smul, hyT, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_pow]
    rw [heq]
    exact Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _
      (Submodule.smul_mono le_rfl inf_le_left (hta D))

end

end Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.SplittingOfSubmodules
