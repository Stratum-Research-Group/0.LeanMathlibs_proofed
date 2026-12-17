import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
namespace Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop := ∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x * b = a

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra (O : Subalgebra k K) : Prop := ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x * b = a

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra.mono {S T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra S) (hST : S ≤ T) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra T := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := h x
  exact ⟨a, hST ha, b, hST hb, hb0, hab⟩

private theorem exists_conductor_element [PerfectField k] (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hS : S.FG) (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra S) :
    ∃ d ∈ S, d ≠ 0 ∧ ∀ z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, IsIntegral S z → d * z ∈ S := by
  classical
  let ψ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →ₐ[k] FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := IsScalarTower.toAlgHom k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
  have hψ : Function.Injective ψ := IsFractionRing.injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
  have hψ0 : ∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, x ≠ 0 → ψ x ≠ 0 := fun x hx h => hx (hψ (h.trans (map_zero ψ).symm))
  let A : Subalgebra k (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := S.map ψ
  have hA : A.FG := hS.map ψ
  have hmA : ∀ x ∈ S, ψ x ∈ A := fun x hx => Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have hfr : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A := by
    intro x
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) x
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hF p
    obtain ⟨a', ha', b', hb', hb0', hab'⟩ := hF q
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have ha'0 : a' ≠ 0 := by rw [← hab']; exact mul_ne_zero hq0 hb0'
    refine ⟨ψ (a * b'), hmA _ (S.mul_mem ha hb'), ψ (b * a'), hmA _ (S.mul_mem hb ha'),
      hψ0 _ (mul_ne_zero hb0 ha'0), ?_⟩
    have e1 : ψ p * ψ b = ψ a := by rw [← map_mul, hab]
    have e2 : ψ q * ψ b' = ψ a' := by rw [← map_mul, hab']
    have hb1 := hψ0 _ hb0
    have hb2 := hψ0 _ hb0'
    have hq1 := hψ0 _ hq0
    change ψ p / ψ q = _
    rw [map_mul, map_mul, ← e1, ← e2]
    rw [div_eq_div_iff hq1 (mul_ne_zero hb1 (mul_ne_zero hq1 hb2))]
    ring
  obtain ⟨Y, -, hY⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.exists_finset_span_integralClosure_of_fg hA hfr
  have hden : ∀ T : Finset (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), ∃ d ∈ S, d ≠ 0 ∧ ∀ y ∈ T, ψ d * y ∈ A := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, S.one_mem, one_ne_zero, fun y hy => absurd hy (Finset.notMem_empty y)⟩
    | insert y T _ ih =>
      obtain ⟨d, hd, hd0, hdT⟩ := ih
      obtain ⟨a, ha, b, hb, hb0, hyab⟩ := hfr y
      obtain ⟨b₀, hb₀, rfl⟩ := Subalgebra.mem_map.1 hb
      obtain ⟨a₀, ha₀, rfl⟩ := Subalgebra.mem_map.1 ha
      refine ⟨d * b₀, S.mul_mem hd hb₀, mul_ne_zero hd0 (fun h => hb0 (by rw [h, map_zero])), fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · have : ψ (d * b₀) * (ψ a₀ / ψ b₀) = ψ (d * a₀) := by
          rw [map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ hb0]
        rw [hyab, this]; exact hmA _ (S.mul_mem hd ha₀)
      · rw [map_mul, mul_comm (ψ d), mul_assoc]
        exact A.mul_mem (hmA _ hb₀) (hdT z hz)
  obtain ⟨d, hd, hd0, hdY⟩ := hden Y
  have hspan : ∀ x ∈ Submodule.span A (Y : Set (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))), ψ d * x ∈ A := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hdY x hx
    | zero => rw [mul_zero]; exact A.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact A.add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, mul_left_comm]
      exact A.mul_mem a.2 hx
  refine ⟨d, hd, hd0, fun z hz => ?_⟩
  let φ : S →+* A := ((ψ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).comp (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).codRestrict A
    (fun x => hmA _ x.2)
  have hcomp : (algebraMap A (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp φ =
      (ψ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).comp (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := rfl
  have hzA : IsIntegral A (ψ z) := hz.map_of_comp_eq φ (ψ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) hcomp
  obtain ⟨s, hs, hse⟩ := Subalgebra.mem_map.1 (hspan _ (hY _ hzA))
  have : s = d * z := hψ (by rw [hse, map_mul])
  exact this ▸ hs

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integralClosure_fg [PerfectField k] (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hS : S.FG) (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra S) :
    ((integralClosure S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k).FG := by
  classical
  obtain ⟨d, hd, hd0, hdz⟩ := exists_conductor_element S hS hF
  haveI : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType S).1 hS
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  let N : Submodule S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := Subalgebra.toSubmodule (integralClosure S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
  let f : N →ₗ[S] S :=
    { toFun := fun z => ⟨d * z, hdz z z.2⟩
      map_add' := fun x y => Subtype.ext (by
        change d * ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) + (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = d * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) + d * (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r); ring)
      map_smul' := fun a x => Subtype.ext (by
        change d * ((a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (d * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)); ring) }
  have hf : Function.Injective f := by
    intro x y hxy
    have h := congrArg (fun z : S => (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) hxy
    exact Subtype.ext (mul_left_cancel₀ hd0 h)
  have hNfg : N.FG := by
    haveI := isNoetherian_of_injective f hf
    exact Module.Finite.iff_fg.1 inferInstance
  obtain ⟨t, ht⟩ := hNfg
  obtain ⟨s, hs⟩ := hS
  refine ⟨s ∪ t, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le (fun z hz => ?_)
    rw [Finset.coe_union] at hz
    refine hz.elim (fun hzs => ?_) (fun hzt => ?_)
    · have hzS : z ∈ S := hs ▸ Algebra.subset_adjoin hzs
      exact isIntegral_algebraMap (R := S) (x := (⟨z, hzS⟩ : S))
    · have : z ∈ N := ht ▸ Submodule.subset_span hzt
      exact this
  · intro z hz
    have hzN : z ∈ N := hz
    clear hz
    rw [← ht] at hzN
    induction hzN using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (by rw [Finset.coe_union]; exact Or.inr hx)
    | zero => exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def]
      refine Subalgebra.mul_mem _ ?_ hx
      have ha : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Algebra.adjoin k (s : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := by rw [hs]; exact a.2
      exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left) ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.adjoin_union_fg {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : R.FG) {T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hT : T.Finite) :
    (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ T)).FG := by
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  exact hR.sup ⟨hT.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_fg [PerfectField k] (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : R.FG) (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra R) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hG : G.Finite) (c : K) (n : Fin r → ℤ) : (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n).FG :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integralClosure_fg _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.adjoin_union_fg hR (hG.image _))
    (hF.mono (fun _ hx => Algebra.subset_adjoin (Or.inl hx)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.natMonomial_mem_adjoinLaurentChart (O : Subalgebra k K) (l : Fin r → K) (p : Fin r → ℕ) :
    (single (fun D => (p D : ℤ)) (1 : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l := by
  have e : (single (fun D => (p D : ℤ)) (1 : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∏ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := K) D ^ p D := by
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
    congr 1
    funext D
    rw [Finset.sum_apply, Finset.sum_eq_single D (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_univ D) h)]
    simp
  have hu : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := K) D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l := fun D =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩)))
  rw [e]
  exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l).prod_mem (fun D _ => (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l).pow_mem (hu D) _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.single_zero_mem_adjoinLaurentChart (O : Subalgebra k K) (l : Fin r → K) {a : K} (ha : a ∈ O) :
    (single 0 a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.adjoinLaurentChart_isLaurentFractionSubalgebra (O : Subalgebra k K) (l : Fin r → K) (hO : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, zero_mul _⟩
  | add x y hx hy =>
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hx
    obtain ⟨a', ha', b', hb', hb0', hab'⟩ := hy
    refine ⟨a * b' + a' * b, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha hb') (Subalgebra.mul_mem _ ha' hb),
      b * b', Subalgebra.mul_mem _ hb hb', mul_ne_zero hb0 hb0', ?_⟩
    rw [← hab, ← hab']; ring
  | single m c =>
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hO c
    refine ⟨single 0 a * single (fun D => ((m D).toNat : ℤ)) 1,
      Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.single_zero_mem_adjoinLaurentChart O l ha) (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.natMonomial_mem_adjoinLaurentChart O l _),
      single 0 b * single (fun D => ((-m D).toNat : ℤ)) 1,
      Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.single_zero_mem_adjoinLaurentChart O l hb) (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.natMonomial_mem_adjoinLaurentChart O l _), ?_, ?_⟩
    · rw [AddMonoidAlgebra.single_mul_single, mul_one]
      exact fun h => hb0 (AddMonoidAlgebra.single_eq_zero.1 h)
    · rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, mul_one, mul_one, zero_add, zero_add, hab]
      congr 1
      funext D
      simp only [Pi.add_apply]
      omega

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_fg [PerfectField k] (O : Subalgebra k K) (l : Fin r → K) (hO : O.FG) (hOF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).FG ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) := by
  have hgen : (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l).FG := by
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart
    rw [Set.union_assoc, Set.union_assoc, Algebra.adjoin_union]
    refine Subalgebra.FG.sup ?_
      ⟨((Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _))).toFinset,
        by rw [Set.Finite.coe_toFinset]⟩
    have e : (fun x : K => (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (O : Set K) =
        (AddMonoidAlgebra.singleZeroAlgHom : K →ₐ[k] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) '' (O : Set K) := rfl
    rw [e, Algebra.adjoin_image, Algebra.adjoin_eq]
    exact hO.map _
  exact ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integralClosure_fg _ hgen (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.adjoinLaurentChart_isLaurentFractionSubalgebra O l hOF), (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.adjoinLaurentChart_isLaurentFractionSubalgebra O l hOF).mono
    (fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin hx)⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_finiteType [PerfectField k] (O : Subalgebra k K) (l : Fin r → K) (hO : O.FG) (hOF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O)
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hGn : Gn.Finite) (cn : K) (nn : Fin r → ℤ) (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hGJ : GJ.Finite) (cJ : K)
    (nJ : Fin r → ℤ) :
    Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∧ IsNoetherianRing (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) := by
  have hY := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_fg O l hO hOF
  have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_fg _ hY.1 hY.2 Gn hGn cn nn
  have h1F := hY.2.mono (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
  have h2 : (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ).FG := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_fg _ h1 h1F GJ hGJ cJ nJ
  haveI := (Subalgebra.fg_iff_finiteType _).1 h2
  exact ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
