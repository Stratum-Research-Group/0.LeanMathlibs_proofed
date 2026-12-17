import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartDenominators
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembershipCriteria
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImages
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NonZeroDivisorGenerators
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedChartGluing.DenominatorAlgebra
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.GluedIdealGenerators
universe u

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.isUnit_of_mem_nonZeroDivisors_of_integrallyClosed [IsArtinianRing K] [IsReduced K] (R : Subalgebra A K)
    (hR : ∀ x : K, IsIntegral R x → x ∈ R) (x : R) (hx : x ∈ nonZeroDivisors R) : IsUnit (x : K) := by
  have hy0 := IsArtinian.exists_pow_succ_smul_dvd (x : K) (1 : K)
  refine hy0.elim fun n hn => hn.elim fun y hy => ?_
  have hy' : (x : K) ^ (n + 1) * y = (x : K) ^ n := by
    rw [smul_eq_mul, smul_eq_mul, mul_one] at hy; exact hy
  have h0 : ((x : K) * (1 - x * y)) ^ (n + 1) = 0 := by
    rw [mul_pow]
    linear_combination (-(1 - (x : K) * y) ^ n * (x : K)) * hy'
  have h1 : (x : K) * (1 - x * y) = 0 := IsNilpotent.eq_zero ⟨n + 1, h0⟩
  have h2 : (x : K) * x * y = x := by linear_combination -h1
  have he : (1 - (x : K) * y) * (1 - (x : K) * y) = 1 - (x : K) * y := by linear_combination y * h2
  have heR : 1 - (x : K) * y ∈ R := by
    refine hR _ ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
      Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_one]
    linear_combination he
  have hxe : (⟨1 - (x : K) * y, heR⟩ : R) * x = 0 := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    linear_combination h1
  have he0 : (1 : K) - x * y = 0 := congrArg Subtype.val ((mul_right_mem_nonZeroDivisors_eq_zero_iff hx).1 hxe)
  have hxy : (x : K) * y = 1 := by linear_combination -he0
  exact ⟨⟨(x : K), y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
  {mc : ℕ} (cc : Fin mc → K) {Ch : Type*} (bC : Ch → K) (N : Ch → Set K)

private def coverIdeal (hbs : ∀ α, bC α ∈ Submodule.span A (Set.range cc)) {r : ℕ} (F : Fin r → Ch) (i : Fin mc) :
    Ideal (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) where
  carrier := {f | ∀ β, (f : K) ∈
    Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs (F β)) (cc i))) (N (F β))}
  add_mem' := fun hf hg β => by simpa using add_mem (hf β) (hg β)
  zero_mem' := fun β => by simp
  smul_mem' := fun c f hf β => by
    simp only [smul_eq_mul, MulMemClass.coe_mul]
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mul_mem_span_of_mem (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ _ c.2) (hf β)

private lemma coverIdeal_eq_top (hbs : ∀ α, bC α ∈ Submodule.span A (Set.range cc)) (hcc : ∀ i, IsUnit (cc i)) {r : ℕ}
    (F : Fin r → Ch) (hF : ∀ i, cc i ∈ Submodule.span A (Set.range (bC ∘ F))) (i : Fin mc) (R : Subalgebra A K)
    (hR : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) ≤ R) :
    Ideal.span (Set.range (fun β : Fin r =>
      (⟨_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC (F β)) (cc i), hR (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs (F β)) (cc i))⟩ : R))) = ⊤ := by
  have ha0 := (Submodule.mem_span_range_iff_exists_fun A).1 (hF i)
  refine ha0.elim fun a ha => ?_
  refine _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_eq_top_of_sum_mul_eq_one (R₀ := R) (fun β => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC (F β)) (cc i))
    (fun β => hR (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs (F β)) (cc i))) (fun β => algebraMap A K (a β))
    (fun β => R.algebraMap_mem _) ?_
  have h1 := Ring.mul_inverse_cancel _ (hcc i)
  calc ∑ β, algebraMap A K (a β) * _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC (F β)) (cc i)
      = (∑ β, a β • (bC ∘ F) β) * Ring.inverse (cc i) := by
        simp only [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio, Algebra.smul_def, Finset.sum_mul, Function.comp_apply, mul_assoc]
    _ = 1 := by rw [ha, h1]

private lemma adjoin_le_awaySubalgebra (hbs : ∀ α, bC α ∈ Submodule.span A (Set.range cc)) (hbu : ∀ α, IsUnit (bC α))
    (i : Fin mc) (α β : Ch) {d c₁ c₂ : K} (hd : d ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (hc₁ : c₁ ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i))
    (hc₂ : c₂ ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (h₁ : d = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) * c₁) (h₂ : d = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC β) (cc i) * c₂) :
    Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K)) ≤
      _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hd := by
  rw [Algebra.adjoin_le_iff]
  refine Set.union_subset (fun x hx => ?_) (fun x hx => ?_)
  · exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.denominatorAlgebra_mono_of_dvd _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs α) (cc i)) hd hc₁ h₁ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra cc (hbs α) (hbu α) hx)
  · exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.denominatorAlgebra_mono_of_dvd _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs β) (cc i)) hd hc₂ h₂ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra cc (hbs β) (hbu β) hx)

variable (hbs : ∀ α, bC α ∈ Submodule.span A (Set.range cc)) (hbu : ∀ α, IsUnit (bC α))
  (hcompat : ∀ α β, Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K))) (N α) = Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K))) (N β))
  (hcc : ∀ i, IsUnit (cc i)) {r : ℕ} (F : Fin r → Ch) (hF : ∀ i, cc i ∈ Submodule.span A (Set.range (bC ∘ F)))

include hbu hcompat hcc hF in
private lemma glued_span_le (i : Fin mc) (α : Ch) (f : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (hf : f ∈ coverIdeal cc bC N hbs F i) :
    (f : K) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs α) (cc i))) (N α) := by
  have hvα := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs α) (cc i)
  refine _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mem_of_pow_mul_mem_of_span_eq_top (R₀ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvα) _
    (coverIdeal_eq_top cc bC hbs hcc F hF i _ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvα)) _ _ (fun β => ?_)
  have hvβ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs (F β)) (cc i)
  have hE1 : _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvβ ≤ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvβ hvα) :=
    _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.denominatorAlgebra_mono_of_dvd (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvβ _ hvα rfl
  have hE2 := adjoin_le_awaySubalgebra cc bC hbs hbu i α (F β) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvβ hvα) hvβ hvα
    (mul_comm _ _) rfl
  have hcomp := _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_eq_span_of_le hE2 (hcompat α (F β))
  have hfE : (f : K) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvβ hvα))
      (N (F β)) := _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_span_of_le hE1 _ (hf β)
  rw [← hcomp] at hfE
  have hER : _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvβ hvα) ≤
      _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvα) (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvα hvβ) :=
    _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.denominatorAlgebra_mul_le (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvβ hvα
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.exists_pow_mul_mem_span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvα hvβ) (_root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_span_of_le hER _ hfE)

include hbu hcompat hcc hF in
private lemma glued_span_ge (IS : Ideal A)
    (hsub : ∀ α, N α ⊆ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α)) (algebraMap A K '' (IS : Set A)))
    (i : Fin mc) (α : Ch) (x : K) (hx : x ∈ N α) :
    ∃ (M : ℕ) (f : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)), f ∈ coverIdeal cc bC N hbs F i ∧ (f : K) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ M * x := by
  classical
  have hvα := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs α) (cc i)
  have hxX : x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) := by
    refine _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_of_subset ?_ (hsub α hx)
    rintro _ ⟨a, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ a
  obtain ⟨m, hm⟩ := (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_awaySubalgebra hvα).1 (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra cc (hbs α) (hbu α) hxX)
  have key : ∀ β, ∃ M : ℕ, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ M * x ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs (F β)) (cc i))) (N (F β)) := by
    intro β
    have hvβ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs (F β)) (cc i)
    have hE2 := adjoin_le_awaySubalgebra cc bC hbs hbu i α (F β) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvα hvβ) hvβ hvα rfl
      (mul_comm _ _)
    have hcomp := _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_eq_span_of_le hE2 (hcompat α (F β))
    have hxE : x ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvα hvβ)) (N α) :=
      Submodule.subset_span hx
    rw [hcomp] at hxE
    have hER : _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvα hvβ) ≤
        _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvβ) (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvβ hvα) :=
      _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.denominatorAlgebra_mul_le (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvα hvβ
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.exists_pow_mul_mem_span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvβ hvα) (_root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_span_of_le hER _ hxE)
  choose Mb hMb using key
  set M := m + ∑ β, Mb β with hM
  have hfX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ M * x ∈ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) := by
    have : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ M * x = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ (∑ β, Mb β) * (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ m * x) := by
      rw [hM, pow_add]; ring
    rw [this]; exact (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).pow_mem hvα _) hm
  refine ⟨M, ⟨_, hfX⟩, fun β => ?_, rfl⟩
  have hle : Mb β ≤ M := by
    rw [hM]
    have := Finset.single_le_sum (f := Mb) (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)
    omega
  have : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ M * x = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ (M - Mb β) * (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ Mb β * x) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  show _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (bC α) (cc i) ^ M * x ∈ _
  rw [this]
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mul_mem_span_of_mem (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ _ ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).pow_mem hvα _)) (hMb β)

private lemma coe_mem_span_of_mem_ideal_span {R : Subalgebra A K} {n : ℕ} (g : Fin n → R) {f : R}
    (hf : f ∈ Ideal.span (Set.range g)) : (f : K) ∈ Submodule.span R (Set.range (fun l => (g l : K))) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact Submodule.subset_span ⟨l, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx => simpa [smul_eq_mul] using _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mul_mem_span_of_mem c.2 hx

end

private theorem exists_glued_ideal_generators_of_compatible {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsArtinianRing K] [IsReduced K]
    (IS : Ideal A) {mc : ℕ} (cc : Fin mc → K) {Ch : Type*} (bC : Ch → K) (N : Ch → Set K)
    (hbs : ∀ α, bC α ∈ Submodule.span A (Set.range cc)) (hbu : ∀ α, IsUnit (bC α))
    (hcompat : ∀ α β, Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K))) (N α) = Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K))) (N β))
    (hsub : ∀ α, N α ⊆ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α)) (algebraMap A K '' (IS : Set A)))
    (hpow : ∀ α, ∃ h : ℕ, ∀ x ∈ IS ^ h, algebraMap A K x ∈ N α)
    (hcc : ∀ i, IsUnit (cc i)) {r : ℕ} (F : Fin r → Ch) (hF : ∀ i, cc i ∈ Submodule.span A (Set.range (bC ∘ F)))
    (hnoeth : ∀ i, IsNoetherianRing (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i))) (hIS : ∃ g ∈ IS, IsUnit (algebraMap A K g)) :
    ∃ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG ∧
      ∀ i α, Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K)))
          (Set.range (nnG i)) =
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K))) (N α) := by
  classical
  choose hgt hhgt using hpow
  set e0 := ∑ β, hgt (F β) with he0
  have hpowF : ∀ x ∈ IS ^ e0, ∀ β, algebraMap A K x ∈ N (F β) := fun x hx β =>
    hhgt (F β) x (Ideal.pow_le_pow_right (Finset.single_le_sum (f := fun β => hgt (F β))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)) hx)
  have hIS_Ii : ∀ i (x : A), x ∈ IS ^ e0 →
      (⟨algebraMap A K x, Subalgebra.algebraMap_mem _ x⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ∈ coverIdeal cc bC N hbs F i :=
    fun i x hx β => Submodule.subset_span (hpowF x hx β)
  obtain ⟨x0, hx0IS, hx0u⟩ := hIS
  have hgens : ∀ i, ∃ (n : ℕ) (g : Fin n → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)),
      Ideal.span (Set.range g) = coverIdeal cc bC N hbs F i ∧ ∀ l, g l ∈ nonZeroDivisors (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) := by
    intro i
    have := hnoeth i
    have : IsReduced (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) :=
      isReduced_of_injective (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).val Subtype.val_injective
    refine _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_nonZeroDivisor_generators (coverIdeal cc bC N hbs F i) (hIS_Ii i (x0 ^ e0) (Ideal.pow_mem_pow hx0IS e0)) ?_
    apply _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mem_nonZeroDivisors_of_coe_mem
    show algebraMap A K (x0 ^ e0) ∈ nonZeroDivisors K
    rw [map_pow]
    exact (hx0u.pow e0).mem_nonZeroDivisors
  choose n g hgspan hgnzd using hgens
  have gI : ∀ i l, g i l ∈ coverIdeal cc bC N hbs F i := fun i l => by
    rw [← hgspan i]; exact Ideal.subset_span ⟨l, rfl⟩
  have Ig : ∀ i (f : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)), f ∈ coverIdeal cc bC N hbs F i →
      (f : K) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (fun l => (g i l : K))) := fun i f hf =>
    coe_mem_span_of_mem_ideal_span (g i) (by rw [hgspan i]; exact hf)
  have htie : ∀ i α, Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪
        (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K))) (Set.range (fun l => (g i l : K))) =
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K))) (N α) := by
    intro i α
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.adjoin_chart_union_eq_awaySubalgebra cc (hbs α) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mem_span (A := A) cc i) (hbu α) (hcc i)]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact glued_span_le cc bC N hbs hbu hcompat hcc F hF i α (g i l) (gI i l)
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨M, f, hf, hfx⟩ := glued_span_ge cc bC N hbs hbu hcompat hcc F hF IS hsub i α x hx
      have hw : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (cc i) (bC α) ∈ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs α) (cc i)) :=
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra cc (hbs α) (hbu α) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mem_span (A := A) cc i) (bC α))
      have hx' : x = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (cc i) (bC α) ^ M * (f : K) := by
        rw [hfx, ← mul_assoc, ← mul_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mul_ratio_eq_one (hcc i) (hbu α), one_pow, one_mul]
      rw [SetLike.mem_coe, hx']
      exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mul_mem_span_of_mem (Subalgebra.pow_mem _ hw _) (_root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_span_of_le (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ _) _ (Ig i f hf))
  have hov : ∀ i i', Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪
        (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i') : Set K))) (Set.range (fun l => (g i l : K))) ≤
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i') : Set K)))
        (Set.range (fun l => (g i' l : K))) := by
    intro i i'
    have hw := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mem_span (A := A) cc i') (cc i)
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.adjoin_chart_union_eq_awaySubalgebra cc (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mem_span (A := A) cc i') (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mem_span (A := A) cc i) (hcc i') (hcc i)]
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    refine _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mem_of_pow_mul_mem_of_span_eq_top (R₀ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hw) _
      (coverIdeal_eq_top cc bC hbs hcc F hF i _ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ hw)) _ _ (fun β => ?_)
    have hvβ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs (F β)) (cc i)
    have hE1 : _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvβ ≤
        _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvβ hw) :=
      _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.denominatorAlgebra_mono_of_dvd _ hvβ _ hw rfl
    have hE2 : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i') : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC (F β)) : Set K)) ≤
        _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvβ hw) := by
      rw [Algebra.adjoin_le_iff]
      refine Set.union_subset (fun x hx => ?_)
        (fun x hx => hE1 (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra cc (hbs (F β)) (hbu (F β)) hx))
      exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.denominatorAlgebra_mono_of_dvd _ hw _ hvβ (mul_comm _ _) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra cc (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mem_span (A := A) cc i') (hcc i') hx)
    have hNsub : N (F β) ⊆ Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvβ hw))
        (Set.range (fun l => (g i' l : K))) := by
      intro x hx
      have : x ∈ Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i') : Set K) ∪
          (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC (F β)) : Set K))) (Set.range (fun l => (g i' l : K))) := by
        rw [htie i' (F β)]; exact Submodule.subset_span hx
      exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_span_of_le hE2 _ this
    have hf : ((g i l : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) : K) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i))
        ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).mul_mem hvβ hw)) (Set.range (fun l => (g i' l : K))) :=
      (Submodule.span_le.2 hNsub) (_root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_span_of_le hE1 _ (gI i l β))
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.exists_pow_mul_mem_span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ hw hvβ) (_root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_span_of_le (_root_.Desingularization.FunctorialResolution.NormalizedChartGluing.denominatorAlgebra_mul_le _ hvβ hw) _ hf)
  refine ⟨n, fun i l => (g i l : K), ⟨fun i l => ⟨(g i l).2,
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.isUnit_of_mem_nonZeroDivisors_of_integrallyClosed _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_chart_of_isIntegral cc (cc i)) _ (hgnzd i l)).mem_nonZeroDivisors⟩, fun i l => ?_,
    ⟨e0, fun i x hx => Ig i _ (hIS_Ii i x hx)⟩, fun i i' => le_antisymm (hov i i') ?_⟩, htie⟩
  · refine _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mem_of_pow_mul_mem_of_span_eq_top (R₀ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) _ (coverIdeal_eq_top cc bC hbs hcc F hF i _ le_rfl) _ _ (fun β => ?_)
    have hvβ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs (F β)) (cc i)
    have h1 : N (F β) ⊆ Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hvβ) (algebraMap A K '' (IS : Set A)) :=
      fun x hx => _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.span_subset_span_of_le (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra cc (hbs (F β)) (hbu (F β))) _ (hsub (F β) hx)
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.exists_pow_mul_mem_span hvβ ((Submodule.span_le.2 h1) (gI i l β))
  · have := hov i' i
    rwa [Set.union_comm] at this

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_glued_ideal_generators : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsGlue.{u} :=
  fun _ _ _ _ _ _ _ _ IS _ cc _ bC N hbs hbu hcompat hsub hpow hcc _ F hF hnoeth hIS =>
    exists_glued_ideal_generators_of_compatible IS cc bC N hbs hbu hcompat hsub hpow hcc F hF hnoeth hIS

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.GluedIdealGenerators
