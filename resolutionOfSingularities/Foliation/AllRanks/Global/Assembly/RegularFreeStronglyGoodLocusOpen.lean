import Foliation.AllRanks.Global.Assembly.AwaySubalgebraLocalizations
import Foliation.AllRanks.Global.EtaleSpreading.GoodLocusRegularity
import Foliation.AllRanks.Local.GoodLocus.LocalizedDerivationBasis
import Foliation.AllRanks.Local.GoodLocus.DerivationExtensionLocalization
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodGeneralization

open Foliation.Statement.RationalCharts Foliation.Statement Foliation.AllRanks.Local.GoodLocus Foliation.AllRanks.Global.Assembly

set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_fintype_sum_smul_apply {ι : Type*} [Fintype ι] (c : ι → K) (D : ι → Derivation k K K) (z : K) :
    (∑ i, c i • D i) z = ∑ i, c i * D i z := by
  classical
  have key : ∀ s : Finset ι, (∑ i ∈ s, c i • D i) z = ∑ i ∈ s, c i * D i z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
        smul_eq_mul]
  exact key _

theorem derivationSubmodule_coe_sum_smul {R : Type*} [CommRing R] [Algebra k R] (T : Submodule R (Derivation k R R)) {ι : Type*}
    [Fintype ι] (c : ι → R) (v : ι → T) :
    ((∑ i, c i • v i : T) : Derivation k R R) = ∑ i, c i • (v i : Derivation k R R) := by
  simp [Submodule.coe_sum, Submodule.coe_smul]

theorem isFreeStronglyGoodAtSubring_of_eq (F : Submodule K (Derivation k K K)) {O O' : Subalgebra k K} (h : O = O') :
    IsFreeStronglyGoodAtSubring F O → IsFreeStronglyGoodAtSubring F O' := by
  subst h; exact id

theorem isRegularLocalRing_of_subalgebra_eq {O O' : Subalgebra k K} (h : O = O') : IsRegularLocalRing O → IsRegularLocalRing O' := by
  subst h; exact id

theorem restrictDerivation_mem_foliationTangentSubmodule (F : Submodule K (Derivation k K K)) (R : Subalgebra k K) (D : Derivation k K K) (hD : D ∈ F)
    (h : ∀ z ∈ R, D z ∈ R) : Foliation.AllRanks.Local.Uniformization.restrictDerivation R D h ∈ foliationTangentSubmodule F R :=
  ⟨D, hD, fun _ => rfl⟩

theorem foliationTangentSubmodule_isInvolutive (F : Submodule K (Derivation k K K)) (hinv : ∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F)
    (R : Subalgebra k K) : IsInvolutive (foliationTangentSubmodule F R) := by
  rintro X ⟨D, hD, hX⟩ Y ⟨D', hD', hY⟩
  refine ⟨⁅D, D'⁆, hinv D hD D' hD', fun a => ?_⟩
  rw [Derivation.commutator_apply, Derivation.commutator_apply]
  simp only [Subalgebra.coe_sub, hX, hY]

theorem derivation_mem_localizationAt_of_mem {S : Subalgebra k K} {Q : Ideal S} [Q.IsPrime] (D : Derivation k K K)
    (hD : ∀ a ∈ S, D a ∈ S) : ∀ z ∈ localizationAt S Q, D z ∈ localizationAt S Q := by
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := (mem_subalgebraLocalization_iff_exists_div z).1 hz
  have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_not_mem_prime hb
  have hbb : b * b ∉ Q := fun h => hb ((Ideal.IsPrime.mem_or_mem ‹_› h).elim id id)
  have e : D ((a : K) / (b : K)) =
      (((b * ⟨D a, hD a a.2⟩ - a * ⟨D b, hD b b.2⟩ : S)) : K) / ((b * b : S) : K) := by
    rw [Derivation.leibniz_div]
    push_cast
    simp only [smul_eq_mul]
    field_simp
  rw [e]
  exact div_mem_subalgebraLocalization _ _ hbb

theorem derivation_mem_awaySubalgebra_of_mem {S : Subalgebra k K} {g : S} {hg : (g : K) ≠ 0} (D : Derivation k K K)
    (hD : ∀ a ∈ S, D a ∈ awaySubalgebra S g hg) : ∀ z ∈ awaySubalgebra S g hg, D z ∈ awaySubalgebra S g hg := by
  intro z hz
  obtain ⟨a, n, rfl⟩ := (hz : ∃ a : S, ∃ n : ℕ, z = (a : K) / (g : K) ^ n)
  have hgi : (g : K)⁻¹ ∈ awaySubalgebra S g hg := inv_mem_awaySubalgebra
  have ha : (a : K) ∈ awaySubalgebra S g hg := le_awaySubalgebra a.2
  have hDa : D a ∈ awaySubalgebra S g hg := hD a a.2
  have hDg : D g ∈ awaySubalgebra S g hg := hD g g.2
  have e : (a : K) / (g : K) ^ n = a * ((g : K)⁻¹) ^ n := by rw [div_eq_mul_inv, inv_pow]
  rw [e, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine add_mem (mul_mem ha (mul_mem (Subalgebra.natCast_mem _ _) (mul_mem (pow_mem hgi _)
    (mul_mem (neg_mem (pow_mem hgi _)) hDg)))) (mul_mem (pow_mem hgi _) hDa)

theorem exists_pow_mul_mem_of_forall_mem_awaySubalgebra {S : Subalgebra k K} {g : S} {hg : (g : K) ≠ 0} {ι : Type*} [Fintype ι] (z : ι → K)
    (hz : ∀ i, z i ∈ awaySubalgebra S g hg) : ∃ n : ℕ, ∀ i, (g : K) ^ n * z i ∈ S := by
  classical
  choose a n hn using fun i => (hz i : ∃ a : S, ∃ n : ℕ, z i = (a : K) / (g : K) ^ n)
  refine ⟨∑ i, n i, fun i => ?_⟩
  have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  have e : (g : K) ^ (∑ j, n j) * z i = ((a i * g ^ m : S) : K) := by
    rw [hn i, hm]
    push_cast
    rw [pow_add]
    field_simp
  rw [e]
  exact SetLike.coe_mem _

private theorem derivation_fintype_sum_smul_apply_of_commRing {R : Type*} [CommRing R] [Algebra k R] {ι : Type*} [Fintype ι] (c : ι → R)
    (D : ι → Derivation k R R) (z : R) : (∑ i, c i • D i) z = ∑ i, c i * D i z := by
  classical
  have key : ∀ s : Finset ι, (∑ i ∈ s, c i • D i) z = ∑ i ∈ s, c i * D i z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
        smul_eq_mul]
  exact key _

private theorem div_mem_awaySubalgebra_of_dvd {S : Subalgebra k K} {h b : S} {hh : (h : K) ≠ 0} (hd : b ∣ h)
    (a : S) : (a : K) / (b : K) ∈ awaySubalgebra S h hh := by
  obtain ⟨r, rfl⟩ := hd
  have hr : (r : K) ≠ 0 := fun h0 => hh (by rw [Subalgebra.coe_mul, h0, mul_zero])
  refine ⟨a * r, 1, ?_⟩
  rw [pow_one, Subalgebra.coe_mul, Subalgebra.coe_mul, mul_div_mul_right _ _ hr]

private theorem derivation_mem_of_adjoin_eq {S : Subalgebra k K} {s : Set K} (hs : Algebra.adjoin k s = S) (D : Derivation k K K)
    (T : Subalgebra k K) (hST : S ≤ T) (hD : ∀ x ∈ s, D x ∈ T) : ∀ a ∈ S, D a ∈ T := by
  let U : Subalgebra k K :=
    { carrier := {z | z ∈ T ∧ D z ∈ T}
      mul_mem' := by
        rintro x y ⟨hx, hDx⟩ ⟨hy, hDy⟩
        refine ⟨mul_mem hx hy, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx hDy) (mul_mem hy hDx)
      add_mem' := by
        rintro x y ⟨hx, hDx⟩ ⟨hy, hDy⟩
        exact ⟨add_mem hx hy, by rw [map_add]; exact add_mem hDx hDy⟩
      algebraMap_mem' := fun c => ⟨T.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact zero_mem T⟩ }
  have hsS : s ⊆ S := by rw [← hs]; exact Algebra.subset_adjoin
  have hle : S ≤ U := by
    rw [← hs]
    exact Algebra.adjoin_le fun x hx => ⟨hST (hsS hx), hD x hx⟩
  exact fun a ha => (show a ∈ T ∧ D a ∈ T from hle ha).2

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 2000000 in
private theorem free_foliationTangentSubmodule_awaySubalgebra_of_coeff_mem (F : Submodule K (Derivation k K K)) (S : Subalgebra k K)
    (hfrac : ∀ z : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b) {s : Set K} [Fintype s]
    (hsadj : Algebra.adjoin k s = S) (P : Ideal S) [hP : P.IsPrime]
    {ι : Type*} [Fintype ι] (bO : Module.Basis ι (localizationAt S P) (foliationTangentSubmodule F (localizationAt S P)))
    (Dd : ι → Derivation k K K) (hDdF : ∀ i, Dd i ∈ F)
    (hDd : ∀ i, ∀ a : localizationAt S P,
      ((((bO i : foliationTangentSubmodule F (localizationAt S P)) : Derivation k (localizationAt S P) (localizationAt S P)) a : localizationAt S P) : K) = Dd i a)
    {n : ℕ} (η : Fin n → foliationTangentSubmodule F S) (hη : Submodule.span S (Set.range η) = ⊤)
    (E : Fin n → Derivation k K K)
    (hE : ∀ j, ∀ a : S, ((((η j : foliationTangentSubmodule F S) : Derivation k S S) a : S) : K) = E j a)
    (c : Fin n → ι → K) (hEc : ∀ j, E j = ∑ i, c j i • Dd i)
    (h : S) (hh : (h : K) ≠ 0) (hhP : h ∉ P) (hcB : ∀ j i, c j i ∈ awaySubalgebra S h hh)
    (hDs : ∀ i, ∀ x ∈ s, Dd i x ∈ awaySubalgebra S h hh) :
    Module.Free (awaySubalgebra S h hh) (foliationTangentSubmodule F (awaySubalgebra S h hh)) := by
  have hsS : ∀ x ∈ s, x ∈ S := fun x hx => by rw [← hsadj]; exact Algebra.subset_adjoin hx
  have hSB : S ≤ awaySubalgebra S h hh := le_awaySubalgebra
  have hBO : awaySubalgebra S h hh ≤ localizationAt S P := awaySubalgebra_le_subalgebraLocalization hhP
  have hDdSB : ∀ i, ∀ a ∈ S, Dd i a ∈ awaySubalgebra S h hh := fun i =>
    Foliation.AllRanks.Global.Assembly.derivation_mem_of_adjoin_eq hsadj (Dd i) _ hSB (hDs i)
  have hDdB : ∀ i, ∀ z ∈ awaySubalgebra S h hh, Dd i z ∈ awaySubalgebra S h hh :=
    fun i => Foliation.AllRanks.Global.Assembly.derivation_mem_awaySubalgebra_of_mem (Dd i) (hDdSB i)
  let v : ι → foliationTangentSubmodule F (awaySubalgebra S h hh) := fun i =>
    ⟨Foliation.AllRanks.Local.Uniformization.restrictDerivation _ (Dd i) (hDdB i), Foliation.AllRanks.Global.Assembly.restrictDerivation_mem_foliationTangentSubmodule F _ (Dd i) (hDdF i) (hDdB i)⟩
  have hv : ∀ (g : ι → awaySubalgebra S h hh) (z : awaySubalgebra S h hh),
      ((((∑ i, g i • v i : foliationTangentSubmodule F (awaySubalgebra S h hh)) :
        Derivation k (awaySubalgebra S h hh) (awaySubalgebra S h hh)) z : awaySubalgebra S h hh) : K) =
          ∑ i, (g i : K) * Dd i z := by
    intro g z
    rw [Foliation.AllRanks.Global.Assembly.derivationSubmodule_coe_sum_smul, Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply_of_commRing]
    push_cast
    rfl
  have li : LinearIndependent (awaySubalgebra S h hh) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ i, (g i : K) • Dd i = 0 := by
      apply derivation_ext_of_eq_on_fraction_generators S hfrac
      intro a ha
      have h3 := hv g ⟨a, hSB ha⟩
      rw [hg] at h3
      rw [Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply, Derivation.zero_apply]
      simpa using h3.symm
    have hO0 : ∑ i, (⟨g i, hBO (g i).2⟩ : localizationAt S P) • bO i = 0 := by
      apply Subtype.ext
      rw [Foliation.AllRanks.Global.Assembly.derivationSubmodule_coe_sum_smul]
      ext z
      rw [Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply_of_commRing]
      push_cast
      simp only [hDd]
      have h4 := congrArg (fun D : Derivation k K K => D z) h0
      simpa [Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply] using h4
    have h5 := (Fintype.linearIndependent_iff.1 bO.linearIndependent) _ hO0 i
    exact Subtype.ext (by simpa using congrArg Subtype.val h5)
  have sp : ⊤ ≤ Submodule.span (awaySubalgebra S h hh) (Set.range v) := by
    rintro θ -
    have hθ0 : ∃ D ∈ F, ∀ a : awaySubalgebra S h hh,
        ((((θ : foliationTangentSubmodule F (awaySubalgebra S h hh)) : Derivation k (awaySubalgebra S h hh) (awaySubalgebra S h hh)) a :
          awaySubalgebra S h hh) : K) = D a := θ.2
    obtain ⟨D, hDF, hθ⟩ := hθ0
    have hDB : ∀ z ∈ awaySubalgebra S h hh, D z ∈ awaySubalgebra S h hh := fun z hz => by
      rw [← hθ ⟨z, hz⟩]; exact SetLike.coe_mem _
    obtain ⟨N, hN⟩ := Foliation.AllRanks.Global.Assembly.exists_pow_mul_mem_of_forall_mem_awaySubalgebra (S := S) (g := h) (hg := hh) (fun x : s => D x)
      (fun x => hDB _ (hSB (hsS x x.2)))
    have hD'S : ∀ a ∈ S, (((h : K) ^ N) • D) a ∈ S :=
      Foliation.AllRanks.Global.Assembly.derivation_mem_of_adjoin_eq hsadj _ S le_rfl (fun x hx => by
        rw [Derivation.smul_apply, smul_eq_mul]; exact hN ⟨x, hx⟩)
    have hρ := Foliation.AllRanks.Global.Assembly.restrictDerivation_mem_foliationTangentSubmodule F S _ (F.smul_mem ((h : K) ^ N) hDF) hD'S
    have hρspan : (⟨_, hρ⟩ : foliationTangentSubmodule F S) ∈ Submodule.span S (Set.range η) := by
      rw [hη]; trivial
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hρspan
    have hD' : ((h : K) ^ N) • D = ∑ i, (∑ j, (β j : K) * c j i) • Dd i := by
      apply derivation_ext_of_eq_on_fraction_generators S hfrac
      intro a ha
      have h6 := congrArg (fun x : foliationTangentSubmodule F S => (((x : Derivation k S S) ⟨a, ha⟩ : S) : K)) hβ
      simp only [Foliation.AllRanks.Global.Assembly.derivationSubmodule_coe_sum_smul, Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply_of_commRing] at h6
      push_cast at h6
      simp only [hE] at h6
      rw [Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply]
      calc (((h : K) ^ N) • D) a = ∑ j, (β j : K) * E j a := h6.symm
        _ = ∑ j, (β j : K) * ∑ i, c j i * Dd i a := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hEc j, Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply]
        _ = ∑ i, (∑ j, (β j : K) * c j i) * Dd i a := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    have hγ : ∀ i, (∑ j, (β j : K) * c j i) / (h : K) ^ N ∈ awaySubalgebra S h hh := fun i => by
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (sum_mem fun j _ => mul_mem (hSB (β j).2) (hcB j i)) (pow_mem inv_mem_awaySubalgebra N)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨_, hγ i⟩, ?_⟩
    apply Subtype.ext
    ext z
    rw [hv, hθ z]
    have h7 := congrArg (fun D0 : Derivation k K K => D0 z) hD'
    simp only [Derivation.smul_apply, smul_eq_mul, Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply] at h7
    have hhN : (h : K) ^ N ≠ 0 := pow_ne_zero _ hh
    show ∑ i, ((∑ j, (β j : K) * c j i) / (h : K) ^ N) * Dd i z = D z
    calc _ = (∑ i, (∑ j, (β j : K) * c j i) * Dd i z) / (h : K) ^ N := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = D z := by rw [← h7]; field_simp
  exact Module.Free.of_basis (Module.Basis.mk li sp)

private theorem exists_dvd_free_foliationTangentSubmodule_awaySubalgebra (F : Submodule K (Derivation k K K)) (S : Subalgebra k K) (hS : S.FG)
    (hfrac : ∀ z : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b) (P : Ideal S) [hP : P.IsPrime]
    (hgg : IsFreeStronglyGoodAtSubring F (localizationAt S P)) (f : S) (hf : f ∉ P) :
    ∃ h : S, h ∉ P ∧ f ∣ h ∧ ∀ hh : (h : K) ≠ 0,
      Module.Free (awaySubalgebra S h hh) (foliationTangentSubmodule F (awaySubalgebra S h hh)) := by
  classical
  obtain ⟨hloc, hfree, hfin, -⟩ := hgg
  have hSO : S ≤ localizationAt S P := fun a ha => by
    have h1 : (1 : S) ∉ P := fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have := div_mem_subalgebraLocalization (Q := P) ⟨a, ha⟩ 1 h1
    simpa using this
  let bO := Module.Free.chooseBasis (localizationAt S P) (foliationTangentSubmodule F (localizationAt S P))
  have hb : ∀ i, ∃ D ∈ F, ∀ a : localizationAt S P,
      ((((bO i : foliationTangentSubmodule F (localizationAt S P)) : Derivation k (localizationAt S P) (localizationAt S P)) a : localizationAt S P) : K) = D a :=
    fun i => (bO i).2
  choose Dd hDdF hDd using hb
  haveI := subringTangent_finite_of_fg F S hS
  obtain ⟨n, η, hη⟩ := Module.Finite.exists_fin (R := S) (M := foliationTangentSubmodule F S)
  have he : ∀ j, ∃ D ∈ F, ∀ a : S, ((((η j : foliationTangentSubmodule F S) : Derivation k S S) a : S) : K) = D a :=
    fun j => (η j).2
  choose E hEF hE using he
  have hES : ∀ j, ∀ a ∈ S, E j a ∈ S := fun j a ha => by
    rw [← hE j ⟨a, ha⟩]; exact SetLike.coe_mem _
  have hEO : ∀ j, ∀ z ∈ localizationAt S P, E j z ∈ localizationAt S P := fun j => Foliation.AllRanks.Global.Assembly.derivation_mem_localizationAt_of_mem (E j) (hES j)
  let ρ : Fin n → foliationTangentSubmodule F (localizationAt S P) := fun j =>
    ⟨Foliation.AllRanks.Local.Uniformization.restrictDerivation (localizationAt S P) (E j) (hEO j), Foliation.AllRanks.Global.Assembly.restrictDerivation_mem_foliationTangentSubmodule F (localizationAt S P) (E j) (hEF j) (hEO j)⟩
  let c : Fin n → _ → localizationAt S P := fun j => bO.repr (ρ j)
  have hEc : ∀ j, E j = ∑ i, ((c j i : localizationAt S P) : K) • Dd i := by
    intro j
    apply derivation_ext_of_eq_on_fraction_generators S hfrac
    intro a ha
    have hsum := bO.sum_repr (ρ j)
    have h2 := congrArg (fun x : foliationTangentSubmodule F (localizationAt S P) =>
      (((x : Derivation k (localizationAt S P) (localizationAt S P)) ⟨a, hSO ha⟩ : localizationAt S P) : K)) hsum
    simp only [Foliation.AllRanks.Global.Assembly.derivationSubmodule_coe_sum_smul, Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply_of_commRing] at h2
    push_cast at h2
    simp only [hDd] at h2
    rw [Foliation.AllRanks.Global.Assembly.derivation_fintype_sum_smul_apply]
    exact h2.symm
  obtain ⟨s, hsfin, hsadj⟩ := Subalgebra.fg_def.1 hS
  haveI : Fintype s := hsfin.fintype
  have hsS : ∀ x ∈ s, x ∈ S := fun x hx => by rw [← hsadj]; exact Algebra.subset_adjoin hx
  have hDdO : ∀ i, ∀ x ∈ S, Dd i x ∈ localizationAt S P := fun i x hx => by
    rw [← hDd i ⟨x, hSO hx⟩]; exact SetLike.coe_mem _
  let val : ((Module.Free.ChooseBasisIndex (localizationAt S P) (foliationTangentSubmodule F (localizationAt S P))) × Fin n) ⊕
      ((Module.Free.ChooseBasisIndex (localizationAt S P) (foliationTangentSubmodule F (localizationAt S P))) × s) → K :=
    Sum.elim (fun p => ((c p.2 p.1 : localizationAt S P) : K)) (fun p => Dd p.1 p.2)
  have hval : ∀ t, val t ∈ localizationAt S P := by
    rintro (⟨i, j⟩ | ⟨i, x⟩)
    · exact (c j i).2
    · exact hDdO i x (hsS x x.2)
  choose num den hden hnd using fun t => (mem_subalgebraLocalization_iff_exists_div (val t)).1 (hval t)
  have hhP : f * ∏ t, den t ∉ P := by
    intro hm
    rcases hP.mem_or_mem hm with h1 | h1
    · exact hf h1
    · obtain ⟨t, -, ht⟩ := Ideal.IsPrime.prod_mem_iff.1 h1
      exact hden t ht
  have hdvd : ∀ t, den t ∣ f * ∏ t, den t := fun t =>
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem den (Finset.mem_univ t)) f
  refine ⟨f * ∏ t, den t, hhP, dvd_mul_right _ _, ?_⟩
  generalize f * ∏ t, den t = h at hhP hdvd ⊢
  intro hh
  have hvalB : ∀ t, val t ∈ awaySubalgebra S h hh := fun t => by
    rw [hnd t]
    exact Foliation.AllRanks.Global.Assembly.div_mem_awaySubalgebra_of_dvd (hdvd t) (num t)
  exact Foliation.AllRanks.Global.Assembly.free_foliationTangentSubmodule_awaySubalgebra_of_coeff_mem F S hfrac hsadj P bO Dd hDdF hDd η hη E hE (fun j i => ((c j i : localizationAt S P) : K)) hEc
    h hh hhP (fun j i => hvalB (Sum.inl (i, j))) (fun i x hx => hvalB (Sum.inr (i, ⟨x, hx⟩)))

set_option maxHeartbeats 4000000 in
theorem exists_basicOpen_isRegularLocalRing_isFreeStronglyGoodAtSubring [CharZero k] [IsAlgClosed k] (F : Submodule K (Derivation k K K))
    (hinv : ∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) (S : Subalgebra k K) (hS : S.FG)
    (hfrac : ∀ z : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b) (P : Ideal S) [hP : P.IsPrime]
    (hreg : IsRegularLocalRing (localizationAt S P)) (hgg : IsFreeStronglyGoodAtSubring F (localizationAt S P)) :
    ∃ g : S, g ∉ P ∧ ∀ (Q : Ideal S) [Q.IsPrime], g ∉ Q →
      IsRegularLocalRing (localizationAt S Q) ∧ IsFreeStronglyGoodAtSubring F (localizationAt S Q) := by
  obtain ⟨f, hfP, hregf⟩ := Foliation.AllRanks.Global.EtaleSpreading.exists_basicOpen_isRegularLocalRing S hS P hreg
  obtain ⟨h, hhP, hfh, hfree⟩ := Foliation.AllRanks.Global.Assembly.exists_dvd_free_foliationTangentSubmodule_awaySubalgebra F S hS hfrac P hgg f hfP
  have hh : (h : K) ≠ 0 := coe_ne_zero_of_not_mem_prime hhP
  haveI hBfree := hfree hh
  have hBfg : (awaySubalgebra S h hh).FG := awaySubalgebra_fg hS
  haveI : Algebra.FiniteType k (awaySubalgebra S h hh) := (Subalgebra.fg_iff_finiteType _).1 hBfg
  haveI hBfin : Module.Finite (awaySubalgebra S h hh) (foliationTangentSubmodule F (awaySubalgebra S h hh)) := subringTangent_finite_of_fg F _ hBfg
  have hfQ : ∀ Q : Ideal S, Q.IsPrime → h ∉ Q → f ∉ Q := fun Q _ hhQ hf => hhQ (by
    obtain ⟨r, hr⟩ := hfh
    rw [hr]
    exact Q.mul_mem_right r hf)
  have hregB : ∀ (Q' : Ideal (awaySubalgebra S h hh)) [Q'.IsPrime],
      IsRegularLocalRing (Localization.AtPrime Q') := by
    intro Q' _
    rw [← isRegularLocalRing_subalgebraLocalization_iff, subalgebraLocalization_awaySubalgebra_eq_contraction]
    exact hregf _ inferInstance (hfQ _ inferInstance (not_mem_awaySubalgebraContraction Q'))
  have hS0 : S ≤ awaySubalgebra S h hh := le_awaySubalgebra
  have hGG0 : IsFreeStronglyGoodAtSubring F (localizationAt (awaySubalgebra S h hh) (primeBelowSubalgebraLocalization (awaySubalgebra_le_subalgebraLocalization (hg := hh) hhP))) :=
    Foliation.AllRanks.Global.Assembly.isFreeStronglyGoodAtSubring_of_eq F (subalgebraLocalization_primeBelow_eq_of_between hS0 (awaySubalgebra_le_subalgebraLocalization hhP)).symm hgg
  obtain ⟨-, -, hsg0⟩ := (isFreeStronglyGoodAtSubring_subalgebraLocalization_iff_localizeDerivationModule F _ hBfg _).1 hGG0
  obtain ⟨g', hg'0, hspread⟩ := sgLocus_isOpen k (awaySubalgebra S h hh) hregB (foliationTangentSubmodule F (awaySubalgebra S h hh))
    hBfree hBfin (Foliation.AllRanks.Global.Assembly.foliationTangentSubmodule_isInvolutive F hinv _) _ hsg0
  obtain ⟨a, m, ham⟩ := (g'.2 : ∃ a : S, ∃ m : ℕ, (g' : K) = (a : K) / (h : K) ^ m)
  have hhm : ∀ Q : Ideal S, Q.IsPrime → h ∉ Q → h ^ m ∉ Q := fun Q hQ hhQ hm =>
    hhQ (hQ.mem_of_pow_mem m hm)
  have hunit : ∀ (Q : Ideal S) [Q.IsPrime] (hhQ : h ∉ Q),
      g' ∉ primeBelowSubalgebraLocalization (awaySubalgebra_le_subalgebraLocalization (hg := hh) hhQ) ↔ a ∉ Q := by
    intro Q _ hhQ
    rw [mem_primeBelowSubalgebraLocalization, not_not]
    have e : Subalgebra.inclusion (awaySubalgebra_le_subalgebraLocalization (hg := hh) hhQ) g' =
        ⟨(a : K) / ((h ^ m : S) : K), div_mem_subalgebraLocalization a (h ^ m) (hhm Q inferInstance hhQ)⟩ :=
      Subtype.ext (by simp [ham])
    rw [e]
    constructor
    · intro hu ha
      exact not_isUnit_div_subalgebraLocalization a (h ^ m) ha (hhm Q inferInstance hhQ) hu
    · intro ha
      exact isUnit_div_subalgebraLocalization a (h ^ m) ha (hhm Q inferInstance hhQ)
  refine ⟨h * a, ?_, ?_⟩
  · intro hm
    rcases hP.mem_or_mem hm with h1 | h1
    · exact hhP h1
    · exact (hunit P hhP).1 hg'0 h1
  intro Q _ hgQ
  have hhQ : h ∉ Q := fun h1 => hgQ (Q.mul_mem_right a h1)
  have haQ : a ∉ Q := fun h1 => hgQ (Q.mul_mem_left h h1)
  refine ⟨hregf Q inferInstance (hfQ Q inferInstance hhQ), ?_⟩
  have hsg := hspread (primeBelowSubalgebraLocalization (awaySubalgebra_le_subalgebraLocalization (hg := hh) hhQ)) ((hunit Q hhQ).2 haQ)
  let δ := Module.Free.chooseBasis (awaySubalgebra S h hh) (foliationTangentSubmodule F (awaySubalgebra S h hh))
  have hfr : Module.Free (Localization.AtPrime (primeBelowSubalgebraLocalization (awaySubalgebra_le_subalgebraLocalization (hg := hh) hhQ)))
      (localizeDerivationModule (foliationTangentSubmodule F (awaySubalgebra S h hh)) (primeBelowSubalgebraLocalization (awaySubalgebra_le_subalgebraLocalization (hg := hh) hhQ))) := by
    rw [localizeDerivationModule_eq_span_localizeDerivation _ δ]
    exact Module.Free.of_basis (Module.Basis.span (linearIndependent_localizeDerivation _ δ))
  have hfi : Module.Finite (Localization.AtPrime (primeBelowSubalgebraLocalization (awaySubalgebra_le_subalgebraLocalization (hg := hh) hhQ)))
      (localizeDerivationModule (foliationTangentSubmodule F (awaySubalgebra S h hh)) (primeBelowSubalgebraLocalization (awaySubalgebra_le_subalgebraLocalization (hg := hh) hhQ))) := by
    rw [localizeDerivationModule_eq_span_localizeDerivation _ δ]
    exact Module.Finite.of_basis (Module.Basis.span (linearIndependent_localizeDerivation _ δ))
  exact Foliation.AllRanks.Global.Assembly.isFreeStronglyGoodAtSubring_of_eq F (subalgebraLocalization_primeBelow_eq_of_between hS0 (awaySubalgebra_le_subalgebraLocalization hhQ))
    ((isFreeStronglyGoodAtSubring_subalgebraLocalization_iff_localizeDerivationModule F _ hBfg _).2 ⟨hfr, hfi, hsg⟩)

end Foliation.AllRanks.Global.Assembly
