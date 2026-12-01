import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.NumberTheory.Padics.ProperSpace

section
open Filter Topology

namespace KovacsNagy

abbrev Space (n : ℕ) := Fin n → ZMod 2


noncomputable def weight {k n : ℕ} (S : Finset (Space n)) (a : Space k →ᵃ[ZMod 2] Space n) :
    ℕ := by
  classical exact (Finset.univ.filter fun v => a v ∈ S).card

def Forces (n k m t : ℕ) : Prop :=
  ∀ S : Finset (Space n), S.card = m →
    ∃ a : Space k →ᵃ[ZMod 2] Space n, Function.Injective a ∧ weight S a = t

noncomputable def exceptional (n k t : ℕ) : Finset ℕ := by
  classical exact (Finset.range (2^n+1)).filter fun m => ¬ Forces n k m t

theorem mem_exceptional {n k m t : ℕ} :
    m ∈ exceptional n k t ↔ m ≤ 2^n ∧ ¬ Forces n k m t := by
  classical simp [exceptional]

end KovacsNagy
end

section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KovacsNagy

def pixel (n m : ℕ) : Set ℝ := Ico ((m:ℝ)/2^n) (((m:ℝ)+1)/2^n)
def pixels (E : ℕ → Finset ℕ) (n : ℕ) : Set ℝ := ⋃ m ∈ E n, pixel n m
def tails (E : ℕ → Finset ℕ) (j : ℕ) : Set ℝ := ⋃ n ≥ j, pixels E n

def cluster (E : ℕ → Finset ℕ) : Set ℝ :=
  {x | ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∃ n ≥ j, ∃ m ∈ E n, |x - (m:ℝ)/2^n| < ε}

def dyadics : Set ℝ := Set.range (fun p : ℕ × ℕ => (p.1:ℝ)/2^p.2)

theorem pixel_volume (E : ℕ → Finset ℕ) (n : ℕ) :
    volume.real (pixels E n) = ((E n).card : ℝ)/2^n := by
  have hpow : (0:ℝ) < 2^n := by positivity
  have hd : (↑(E n) : Set ℕ).PairwiseDisjoint (pixel n) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h | h
    · have hle : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      exact (not_lt_of_ge ((div_le_div_of_nonneg_right hle hpow.le).trans hy.1)) hx.2
    · have hle : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      exact (not_lt_of_ge ((div_le_div_of_nonneg_right hle hpow.le).trans hx.1)) hy.2
  unfold pixels
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ico)
    (fun _ _ => measure_Ico_lt_top.ne)]
  have hvol (m : ℕ) : volume.real (pixel n m) = 1/(2:ℝ)^n := by
    rw [pixel, Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) hpow.le)]
    ring
  simp [hvol, div_eq_mul_inv]

theorem grid_vanishing (E : ℕ → Finset ℕ) (hbound : ∀ n, ∀ m ∈ E n, m ≤ 2^n)
    (hc : (cluster E).Countable) :
    Tendsto (fun n => ((E n).card : ℝ)/(2:ℝ)^n) atTop (𝓝 0) := by
  have hm (n : ℕ) : MeasurableSet (tails E n) := by
    unfold tails pixels pixel
    measurability
  have hsub (j : ℕ) : tails E j ⊆ Icc (0:ℝ) 2 := by
    intro x hx
    simp only [tails, pixels, mem_iUnion, exists_prop] at hx
    obtain ⟨n,_,m,hm,hx⟩ := hx
    have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hp : (0:ℝ) < 2^n := by positivity
    have hmn : (m:ℝ) ≤ 2^n := by exact_mod_cast hbound n m hm
    refine ⟨le_trans (by positivity : 0 ≤ (m:ℝ)/2^n) hx.1, hx.2.le.trans ?_⟩
    apply (div_le_iff₀ hp).mpr
    linarith
  have hanti : Antitone (tails E) := by
    intro i j hij x hx
    simp only [tails, mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨n,hn,hx⟩ := hx
    exact ⟨n,hij.trans hn,hx⟩
  have hlim : (⋂ j, tails E j) ⊆ cluster E := by
    intro x hx ε hε j
    have hdec := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 2⁻¹ by norm_num) (show (2:ℝ)⁻¹ < 1 by norm_num)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hdec.eventually_lt_const hε)
    have hx' := mem_iInter.mp hx (max N j)
    simp only [tails, pixels, mem_iUnion, exists_prop] at hx'
    obtain ⟨n,hn,m,hm,hx'⟩ := hx'
    refine ⟨n,(le_max_right N j).trans hn,m,hm,?_⟩
    have hh := hN n ((le_max_left N j).trans hn)
    rw [inv_pow] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr hx'.1)]
    calc x - (m:ℝ)/2^n < ((m:ℝ)+1)/2^n - (m:ℝ)/2^n := sub_lt_sub_right hx'.2 _
         _ = ((2:ℝ)^n)⁻¹ := by ring
         _ < ε := hh
  have hz : volume (⋂ j, tails E j) = 0 := (hc.mono hlim).measure_zero volume
  have hfinite (j : ℕ) : volume (tails E j) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono (hsub j))
  have ht := tendsto_measure_iInter_atTop (μ := volume) (fun n => (hm n).nullMeasurableSet)
    hanti ⟨0,hfinite 0⟩
  rw [hz] at ht
  have htr := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp ht
  change Tendsto (fun j => volume.real (tails E j)) atTop (𝓝 (ENNReal.toReal (0:ℝ≥0∞))) at htr
  simp only [ENNReal.toReal_zero] at htr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htr
  · exact Filter.Eventually.of_forall (fun _ => by positivity)
  · apply Filter.Eventually.of_forall
    intro n
    rw [← pixel_volume]
    exact measureReal_mono (by intro x hx; exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩)
      (hfinite n)

end KovacsNagy
end

section
open Set Filter MeasureTheory Topology

namespace KovacsNagy

abbrev Domain := (ℕ × ℕ) → ℤ_[2]


def periods (A : Set Domain) : AddSubgroup Domain where
  carrier := {h | ∀ x, x + h ∈ A ↔ x ∈ A}
  zero_mem' := by simp
  add_mem' := by
    intro h j hh hj x
    rw [← add_assoc, hj, hh]
  neg_mem' := by
    intro h hh x
    simpa using (hh (x + -h)).symm



theorem periods_open {A : Set Domain} (hA : IsClopen A) : IsOpen (periods A : Set Domain) := by
  let R : Set (Domain × Domain) := (fun p => p.2 + p.1) ⁻¹' A ∩ Prod.snd ⁻¹' A ∪
    (fun p => p.2 + p.1) ⁻¹' Aᶜ ∩ Prod.snd ⁻¹' Aᶜ
  have hopen : IsOpen R :=
    ((hA.2.preimage (continuous_snd.add continuous_fst)).inter
      (hA.2.preimage continuous_snd)).union
    ((hA.1.isOpen_compl.preimage (continuous_snd.add continuous_fst)).inter
      (hA.1.isOpen_compl.preimage continuous_snd))
  have hsub : ({0} : Set Domain) ×ˢ (univ : Set Domain) ⊆ R := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    obtain rfl : x = 0 := hx
    simp [R, or_not]
  obtain ⟨u,v,hu,_,h0,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  apply (periods A).isOpen_of_mem_nhds (g := 0)
  apply Filter.mem_of_superset (hu.mem_nhds (h0 (mem_singleton _)))
  intro h hh x
  have hR := huv (show (h,x) ∈ u ×ˢ v from ⟨hh, hv (mem_univ _)⟩)
  change (x+h ∈ A ∧ x ∈ A) ∨ (x+h ∉ A ∧ x ∉ A) at hR
  tauto

theorem clopen_finite_quotient {A : Set Domain} (ha : IsClopen A) :
    Finite (Domain ⧸ periods A) ∧
    ∃ B : Set (Domain ⧸ periods A), A = (QuotientAddGroup.mk' (periods A)) ⁻¹' B := by
  let : DiscreteTopology (Domain ⧸ periods A) := QuotientAddGroup.discreteTopology (periods_open ha)
  refine ⟨finite_of_compact_of_discrete, (QuotientAddGroup.mk' (periods A)) '' A, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y,hy,he⟩
    have hp := QuotientAddGroup.eq.mp he
    have h := (hp y).mpr hy
    simpa using h

end KovacsNagy
end

section
open Set MeasureTheory Topology
namespace KovacsNagy



noncomputable instance : MeasurableSpace Domain := borel Domain
instance : BorelSpace Domain := ⟨rfl⟩

noncomputable def filtration (j : ℕ) : AddSubgroup Domain :=
  AddSubgroup.pi univ fun i => (Ideal.span ({(2:ℤ_[2])^(j-(i.1+1))} : Set ℤ_[2])).toAddSubgroup

theorem filtration_full (j : ℕ) (hj : j ≤ 1) : filtration j = ⊤ := by
  ext x
  simp only [filtration, AddSubgroup.mem_pi, Set.mem_univ, true_implies, AddSubgroup.mem_top, iff_true]
  intro i
  have h : j - (i.1+1) = 0 := by omega
  simp [h]

theorem filtration_closed (j : ℕ) : IsClosed (filtration j : Set Domain) := by
  have he : (filtration j : Set Domain) =
      ⋂ i : ℕ × ℕ, {x : Domain | ‖x i‖ ≤ (2:ℝ)^(-(j-(i.1+1):ℕ):ℤ)} := by
    ext x
    simp only [filtration, AddSubgroup.mem_pi, SetLike.mem_coe, Set.mem_univ, true_implies,
      mem_iInter, mem_ofPred_eq]
    exact forall_congr' fun i => (PadicInt.norm_le_pow_iff_mem_span_pow _ _).symm
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (continuous_apply i).norm continuous_const

private theorem quotient_card_pow_two (A : Set Domain) [Fintype (Domain ⧸ (periods A))] :
    ∃ a : ℕ, Fintype.card (Domain ⧸ (periods A)) = 2^a := by
  classical
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Fintype.card_ne_zero ?_⟩
  intro p hp hd
  by_contra hn
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hn)
  have hunit : IsUnit (p : ℤ_[2]) := by
    apply PadicInt.isUnit_iff.mpr
    change ‖((p : ℤ_[2]) : ℚ_[2])‖ = 1
    exact_mod_cast (Padic.norm_natCast_eq_one_iff.mpr hcop)
  obtain ⟨u,hu⟩ := hunit
  have hsur : Function.Surjective (fun x : Domain ⧸ (periods A) => p • x) := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (periods A) x
    refine ⟨QuotientAddGroup.mk' (periods A) (fun i => (↑(u⁻¹) : ℤ_[2]) * y i), ?_⟩
    dsimp only
    rw [← map_nsmul]
    apply congrArg (QuotientAddGroup.mk' (periods A))
    funext i
    change p • ((↑(u⁻¹) : ℤ_[2]) * y i) = _
    rw [nsmul_eq_mul, ← hu, ← mul_assoc]
    simp
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p hd
  have hx0 : p • x = p • (0 : Domain ⧸ (periods A)) := by
    rw [nsmul_zero, ← hx]; exact addOrderOf_nsmul_eq_zero x
  have heq := Finite.injective_iff_surjective.mpr hsur hx0
  rw [heq,addOrderOf_zero] at hx
  exact hp.ne_one hx.symm


theorem clopen_dyadic (μ : Measure Domain) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {A : Set Domain} (hA : IsClopen A) : μ.real A ∈ dyadics := by
  classical
  let K := periods A
  obtain ⟨hfin,B,hB⟩ := clopen_finite_quotient hA
  let : Finite (Domain ⧸ K) := hfin
  let _ := Fintype.ofFinite (Domain ⧸ K)
  let : DiscreteTopology (Domain ⧸ K) := QuotientAddGroup.discreteTopology (periods_open hA)
  let q := QuotientAddGroup.mk' K
  have hf (y : Domain ⧸ K) : MeasurableSet (q ⁻¹' {y}) :=
    ((isOpen_discrete _).preimage (QuotientAddGroup.continuous_mk (N := K))).measurableSet
  let c := μ.real (q ⁻¹' {0})
  have mass (y : Domain ⧸ K) : μ.real (q ⁻¹' {y}) = c := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective K y
    have he : (fun x => a+x) ⁻¹' (q ⁻¹' {q a}) = q ⁻¹' {0} := by
      ext x
      change q (a+x) = q a ↔ q x = 0
      simp
    have hv := (measurePreserving_add_left μ a).measure_preimage (hf (q a)).nullMeasurableSet
    rw [he] at hv
    exact congrArg ENNReal.toReal hv.symm
  have total := sum_measureReal_preimage_singleton (μ := μ) (f := q) Finset.univ (fun y _ => hf y)
  have hunit : μ.real univ = 1 := by simp [Measure.real_def]
  simp only [mass, Finset.sum_const,Finset.card_univ,Finset.coe_univ,preimage_univ,
    hunit, nsmul_eq_mul] at total
  obtain ⟨a,ha⟩ := quotient_card_pow_two A
  have hpart := sum_measureReal_preimage_singleton (μ := μ) (f := q)
    (Finset.univ.filter (fun x => x ∈ B)) (fun y _ => hf y)
  let m := (Finset.univ.filter (fun x => x ∈ B)).card
  have hpart' : (m:ℝ)*c = μ.real A := by
    rw [hB]
    simp only [mass, Finset.sum_const, nsmul_eq_mul] at hpart
    simpa [m,q,K] using hpart
  refine ⟨(m,a),?_⟩
  change (m:ℝ)/(2:ℝ)^a = μ.real A
  rw [← hpart', div_eq_iff (by positivity : (2:ℝ)^a ≠ 0)]
  rw [ha,Nat.cast_pow,Nat.cast_ofNat] at total
  calc (m:ℝ) = m * ((2:ℝ)^a*c) := by rw [total,mul_one]
       _ = _ := by ring

end KovacsNagy
end

section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace KovacsNagy

theorem product_error {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i, u i ∈ Icc 0 1) (hv : ∀ i, v i ∈ Icc 0 1) :
    |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    let U := ∏ i ∈ s, u i
    let V := ∏ i ∈ s, v i
    have hU : |U| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hu i).1))]
      exact Finset.prod_le_one (fun i _ => (hu i).1) (fun i _ => (hu i).2)
    change |u a * U - v a * V| ≤ _
    calc _ = |(u a - v a)*U + v a*(U-V)| := by congr 1; ring
         _ ≤ |(u a - v a)*U| + |v a*(U-V)| := abs_add_le _ _
         _ ≤ |u a-v a| * 1 + 1*|U-V| := by
           simp only [abs_mul]
           exact add_le_add (mul_le_mul_of_nonneg_left hU (abs_nonneg _))
             (mul_le_mul_of_nonneg_right (by simpa [abs_of_nonneg (hv a).1] using (hv a).2) (abs_nonneg _))
         _ ≤ _ := by simpa [U,V] using add_le_add_left ih |u a-v a|

private theorem int01 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hb x).1] using (hb x).2)

variable {X Y T ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [R1Space X] [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [R1Space Y]
  [TopologicalSpace T] [Fintype ι] {μ : Measure X} [IsFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] {ν : Measure Y} [IsFiniteMeasure ν]


theorem continuous_pattern (p : ι → Y → ℝ) (hm : ∀ i, Measurable (p i))
    (hb : ∀ i y, p i y ∈ Icc 0 1) (e : ι → T → C(X,Y))
    (he : ∀ i, Continuous (e i)) (hp : ∀ i t, MeasurePreserving (e i t) μ ν) :
    Continuous (fun t => ∫ x, ∏ i, p i (e i t x) ∂μ) := by
  classical
  have hL (i) : MemLp (p i) 1 ν := memLp_one_iff_integrable.mpr (int01 (hm i) (hb i))
  let F (i : ι) (t : T) := Lp.compMeasurePreserving (e i t) (hp i t) ((hL i).toLp (p i))
  have hF (i) : Continuous (F i) :=
    continuous_const.compMeasurePreservingLp (he i) (hp i) (by norm_num)
  have hrep (i t) : (F i t : X → ℝ) =ᵐ[μ] fun x => p i (e i t x) :=
    (Lp.coeFn_compMeasurePreserving _ (hp i t)).trans
      ((hp i t).quasiMeasurePreserving.ae_eq_comp (hL i).coeFn_toLp)
  let w (t : T) (x : X) := ∏ i, p i (e i t x)
  have hw (t) : Integrable (w t) μ := by
    apply int01 (Finset.measurable_prod _ fun i _ => (hm i).comp (hp i t).measurable)
    intro x
    exact ⟨Finset.prod_nonneg fun i _ => (hb i _).1,
      Finset.prod_le_one (fun i _ => (hb i _).1) (fun i _ => (hb i _).2)⟩
  have bound (t t' : T) :
      dist (∫ x, w t x ∂μ) (∫ x, w t' x ∂μ) ≤ ∑ i, dist (F i t) (F i t') := by
    have hint (i t) : Integrable (fun x => p i (e i t x)) μ :=
      int01 ((hm i).comp (hp i t).measurable) (fun _ => hb i _)
    rw [Real.dist_eq, ← integral_sub (hw t) (hw t')]
    calc _ ≤ ∫ x, |w t x - w t' x| ∂μ := by simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) (fun x => w t x - w t' x))
         _ ≤ ∫ x, ∑ i, |p i (e i t x) - p i (e i t' x)| ∂μ := by
           apply integral_mono ((hw t).sub (hw t')).abs
             (integrable_finsetSum _ fun i _ => ((hint i t).sub (hint i t')).abs)
           intro x
           exact product_error _ _ _ (fun i => hb i _) (fun i => hb i _)
         _ = ∑ i, dist (F i t) (F i t') := by
           rw [integral_finsetSum Finset.univ (f := fun i x => |p i (e i t x) - p i (e i t' x)|) fun i _ => ((hint i t).sub (hint i t')).abs]
           apply Finset.sum_congr rfl
           intro i _
           rw [L1.dist_eq_integral_dist]
           apply integral_congr_ae
           filter_upwards [hrep i t, hrep i t'] with x hx hy
           simp only [Real.dist_eq, hx, hy]
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs : Continuous (fun t => ∑ i, dist (F i t) (F i a)) :=
    continuous_finsetSum _ fun i _ => (hF i).dist continuous_const
  exact squeeze_zero (fun _ => dist_nonneg) (fun t => bound t a) (by simpa using hs.tendsto a)

end KovacsNagy
end

section
open Set Filter MeasureTheory Topology

namespace KovacsNagy

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

variable [μ.InnerRegularCompactLTTop]

omit [T2Space G] [SecondCountableTopology G] in

theorem continuous_shifts {ι : Type*} [Fintype ι] (p : ι → G → ℝ)
    (hm : ∀ i, Measurable (p i)) (hb : ∀ i x, p i x ∈ Icc 0 1) :
    Continuous (fun s : ι → G => ∫ x, ∏ i, p i (s i + x) ∂μ) := by
  let e (i : ι) : C((ι → G), C(G,G)) :=
    (⟨fun a : (ι → G) × G => a.1 i + a.2,
      ((continuous_apply i).comp continuous_fst).add continuous_snd⟩ : C((ι → G) × G,G)).curry
  exact continuous_pattern p hm hb (fun i s => e i s) (fun i => (e i).continuous)
    (fun i s => measurePreserving_add_left μ (s i))

end KovacsNagy
end

section
open Filter Set MeasureTheory Topology

namespace KovacsNagy
namespace Local


def Vertex : ℕ → Type
  | 0 => Unit
  | n+1 => Sum (Vertex n) (Vertex n)

instance finiteVertices : (n : ℕ) → Fintype (Vertex n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI := finiteVertices n
    exact inferInstanceAs (Fintype (Vertex n ⊕ Vertex n))

def root : (n : ℕ) → Vertex n
  | 0 => ()
  | n+1 => Sum.inl (root n)

instance (n : ℕ) : Nonempty (Vertex n) := ⟨root n⟩

inductive Shape {G : Type*} [AddCommGroup G] : (n : ℕ) → (Vertex n → G) → Prop
  | point : Shape 0 0
  | step {n s} : Shape n s → (h : G) → Shape (n+1) (Sum.elim s (fun v => s v+h))

theorem shape_root {G : Type*} [AddCommGroup G] {n : ℕ} {s : Vertex n → G}
    (hs : Shape n s) : s (root n) = 0 := by induction hs with
  | point => rfl
  | step _ _ ih => exact ih

inductive Flag : (n : ℕ) → (Vertex n → Bool) → Prop
  | point (b : Bool) : Flag 0 (fun _ => b)
  | step {n w} (hw : Flag n w) (b : Bool) : Flag (n+1) (Sum.elim (fun _ => b) w)

def hits {G ι : Type*} [AddCommGroup G] (c : ι → Set G) (s : ι → G) : Set G :=
  {x | ∀ i, s i+x ∈ c i}

variable {G ι : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] [μ.InnerRegularCompactLTTop]

omit [T2Space G] [SecondCountableTopology G] in
theorem measurable_hits [Fintype ι] {c : ι → Set G} (hc : ∀ i, MeasurableSet (c i))
    (s : ι → G) : MeasurableSet (hits c s) := by
  have eq : hits c s = ⋂ i, (fun x => s i+x) ⁻¹' c i := by ext; simp [hits]
  rw [eq]
  exact MeasurableSet.iInter fun i => (hc i).preimage (measurable_const_add _)

omit [T2Space G] [SecondCountableTopology G] in
theorem near_mono [Fintype ι] [Nonempty ι] (A : Set G) (hm : MeasurableSet A)
    (hp : 0 < μ A) :
    ∀ᶠ s : ι → G in 𝓝 0, 0 < μ (hits (fun _ : ι => A) s) := by
  classical
  let f : G → ℝ := A.indicator 1
  have hf := continuous_shifts (ι := ι) μ (fun _ => f) (fun _ => measurable_one.indicator hm)
    (fun _ x => by by_cases hx : x ∈ A <;> simp [f, hx, Set.mem_Icc])
  have he (s : ι → G) : (∫ x, ∏ i, f (s i + x) ∂μ) = μ.real (hits (fun _ : ι => A) s) := by
    rw [← integral_indicator_one (measurable_hits (fun _ : ι => hm) s)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : ∀ i, s i+x ∈ A <;> simp [f, hits, Set.indicator, Finset.prod_boole, hx]
  have hzero : hits (fun _ : ι => A) (0 : ι → G) = A := by ext; simp [hits]
  have hpos : 0 < ∫ x, ∏ i : ι, f ((0 : ι → G) i + x) ∂μ := by
    rw [he, hzero]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  filter_upwards [(hf.tendsto 0).eventually_const_lt hpos] with s hs
  rw [he] at hs
  exact pos_iff_ne_zero.mpr (fun h => by simp [Measure.real_def, h] at hs)

omit [T2Space G] [μ.InnerRegularCompactLTTop] in
theorem glue_sets {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (a : 0 < μ A) (b : 0 < μ B) : ∃ h, 0 < μ {x ∈ A | x+h ∈ B} := by
  let E : Set (G × G) := (fun p => (p.1,p.1+p.2)) ⁻¹' (A ×ˢ B)
  have he : MeasurableSet E := (hA.prod hB).preimage (measurePreserving_prod_add μ μ).measurable
  have hp := (measurePreserving_prod_add μ μ).measure_preimage (hA.prod hB).nullMeasurableSet
  change (μ.prod μ) E = _ at hp
  rw [Measure.prod_prod] at hp
  by_contra! h
  have hz : (μ.prod μ) E = 0 := by
    rw [Measure.prod_apply_symm he]
    have hh (y : G) : μ ((fun x => (x,y)) ⁻¹' E) = 0 := nonpos_iff_eq_zero.mp (h y)
    simp_rw [hh]
    simp
  exact (mul_ne_zero a.ne' b.ne') (hp.symm.trans hz)

private theorem realize (μ : Measure Domain) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] [μ.InnerRegularCompactLTTop] {z : Domain} (A : Bool → Set Domain) (hm : ∀ b, MeasurableSet (A b))
    (hz : ∀ b (W : Set Domain), IsOpen W → z ∈ W → 0 < μ (W ∩ A b))
    {n w} (flag : Flag n w) :
    ∀ (V : Set Domain), IsOpen V → z ∈ V → ∀ U ∈ 𝓝 (0 : Vertex n → Domain),
      ∃ s ∈ U, Shape n s ∧ 0 < μ (V ∩ hits (fun i => A (w i)) s) := by
  classical
  induction flag with
  | point b =>
    intro V hv zv U hu
    refine ⟨0,mem_of_mem_nhds hu,.point,?_⟩
    have h : hits (fun _ : Vertex 0 => A b) (0 : Vertex 0 → Domain) = A b := by
      ext x; change (∀ _ : Unit, 0+x ∈ A b) ↔ _; simp
    rw [h]
    exact hz b V hv zv
  | @step n w _ b ih =>
    intro V hv zv U hu
    let join (p : (Vertex n → Domain) × Domain) : Vertex (n+1) → Domain :=
      Sum.elim p.1 (fun i => p.1 i+p.2)
    have cj : Continuous join := by
      apply continuous_pi
      rintro (i|i)
      · exact (continuous_apply i).comp continuous_fst
      · exact ((continuous_apply i).comp continuous_fst).add continuous_snd
    have j0 : join (0,0) = 0 := by funext i; cases i <;> simp [join] <;> rfl
    obtain ⟨S,hS,H,hH,hjoin⟩ := mem_nhds_prod_iff.mp
      ((cj.tendsto (0,0)) (j0.symm ▸ hu))
    have hdiff : (fun p : Domain × Domain => p.1-p.2) ⁻¹' H ∈ 𝓝 (z,z) := by
      apply (continuous_fst.sub continuous_snd).tendsto (z,z)
      simpa using hH
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := mem_nhds_prod_iff.mp hdiff
    obtain ⟨W,hWV,hw,zw⟩ := mem_nhds_iff.mp
      (inter_mem (hv.mem_nhds zv) (inter_mem hP hQ))
    have wV : W ⊆ V := fun x hx => (hWV hx).1
    have ws (x y : Domain) (hx : x ∈ W) (hy : y ∈ W) : y-x ∈ H :=
      hPQ (show (y,x) ∈ P ×ˢ Q from ⟨(hWV hy).2.1,(hWV hx).2.2⟩)
    let L := W ∩ A b
    have hl : MeasurableSet L := hw.measurableSet.inter (hm b)
    have hn := near_mono (ι := Vertex n) μ L hl (hz b W hw zw)
    obtain ⟨s,⟨hs,hmass⟩,hshape,hupper⟩ := ih W hw zw _ (inter_mem hS hn)
    let lower := hits (fun _ : Vertex n => L) s
    let upper := W ∩ hits (fun i => A (w i)) s
    obtain ⟨h,hh⟩ := glue_sets μ (measurable_hits (fun _ : Vertex n => hl) s)
      (hw.measurableSet.inter (measurable_hits (fun i => hm (w i)) s)) hmass hupper
    have hroot (x : Domain) (hx : x ∈ lower) : x ∈ W := by
      have hmem := hx (root n)
      simpa [shape_root hshape] using hmem.1
    obtain ⟨x,hx,hy⟩ := nonempty_of_measure_ne_zero hh.ne'
    have hdir : h ∈ H := by simpa using ws x (x+h) (hroot x hx) hy.1
    refine ⟨join (s,h),hjoin (show (s,h) ∈ S ×ˢ H from ⟨hs,hdir⟩),.step hshape h,?_⟩
    apply lt_of_lt_of_le hh (measure_mono ?_)
    rintro x ⟨hx,hy⟩
    refine ⟨wV (hroot x hx),?_⟩
    rintro (i|i)
    · exact (hx i).2
    · change (s i+h)+x ∈ A (w i)
      simpa [add_assoc, add_comm h x] using hy.2 i

end Local
end KovacsNagy
end

section
open Set Topology
namespace KovacsNagy.Local

variable {G : Type*} [AddCommGroup G]


def admissible (F : ℕ → AddSubgroup G) : (n j : ℕ) → (Vertex n → G) → Prop
  | 0, j, c => c () ∈ F j
  | n+1,j,c => admissible F n j (fun i => c (Sum.inl i)) ∧
    admissible F n (j+1) (fun i => c (Sum.inr i) - c (Sum.inl i))

lemma adm_zero (F : ℕ → AddSubgroup G) (n j : ℕ) : admissible F n j 0 := by
  induction n generalizing j with
  | zero => exact (F j).zero_mem
  | succ n ih =>
    constructor
    · exact ih j
    · convert ih (j+1) using 1; funext i; change (0:G)-0=0; simp

lemma adm_add (F : ℕ → AddSubgroup G) (n j : ℕ) {a b : Vertex n → G}
    (ha : admissible F n j a) (hb : admissible F n j b) : admissible F n j (a+b) := by
  induction n generalizing j with
  | zero => exact (F j).add_mem ha hb
  | succ n ih =>
    constructor
    · exact ih j ha.1 hb.1
    · convert ih (j+1) ha.2 hb.2 using 1; funext i
      change (a _+b _)-(a _+b _)=(a _-a _)+(b _-b _); abel

lemma adm_neg (F : ℕ → AddSubgroup G) (n j : ℕ) {a : Vertex n → G}
    (ha : admissible F n j a) : admissible F n j (-a) := by
  induction n generalizing j with
  | zero => exact (F j).neg_mem ha
  | succ n ih =>
    constructor
    · exact ih j ha.1
    · convert ih (j+1) ha.2 using 1; funext i
      change -a _ - -a _ = -(a _ - a _); abel

def cubeGroup (F : ℕ → AddSubgroup G) (n j : ℕ) : AddSubgroup (Vertex n → G) where
  carrier := {c | admissible F n j c}
  add_mem' := adm_add F n j
  zero_mem' := adm_zero F n j
  neg_mem' := adm_neg F n j

theorem constant_admissible {F : ℕ → AddSubgroup G} (n j : ℕ) {a : G} (ha : a ∈ F j) :
    admissible F n j (fun _ => a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    exact ⟨ih, by convert adm_zero F n (j+1) using 1; funext i; change a-a=0; simp⟩

theorem shape_admissible (F : ℕ → AddSubgroup G) (h₁ : F 1 = ⊤)
    {n s} (hs : @Shape G _ n s) : admissible F n 0 s := by
  induction hs with
  | point => exact adm_zero F 0 0
  | @step n s _ h ih =>
    refine ⟨ih, ?_⟩
    change admissible F n 1 (fun i => (s i+h)-s i)
    simpa [add_sub_cancel_left] using
      (constant_admissible (F := F) n 1 (a := h) (h₁ ▸ AddSubgroup.mem_top _))

theorem cubeGroup_closed [TopologicalSpace G] [IsTopologicalAddGroup G]
    (F : ℕ → AddSubgroup G) (hc : ∀ j, IsClosed (F j : Set G)) (n j : ℕ) :
    IsClosed (cubeGroup F n j : Set (Vertex n → G)) := by
  induction n generalizing j with
  | zero => exact (hc j).preimage (continuous_apply ())
  | succ n ih =>
    exact ((ih j).preimage (continuous_pi (fun i => continuous_apply (Sum.inl i)))).inter
      ((ih (j+1)).preimage (continuous_pi (fun i =>
        (continuous_apply (Sum.inr i)).sub (continuous_apply (Sum.inl i)))))

end KovacsNagy.Local
end

section
namespace KovacsNagy.Local

theorem vertex_card (n : ℕ) : Fintype.card (Vertex n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => change Fintype.card (Vertex n ⊕ Vertex n) = _; rw [Fintype.card_sum, ih, pow_succ]; omega

def wordWeight {n : ℕ} (w : Vertex n → Bool) := ∑ i, (w i).toNat

theorem weight_step {n : ℕ} (w : Vertex n → Bool) (b : Bool) :
    wordWeight (n := n+1) (Sum.elim (fun _ => b) w) = 2^n * b.toNat + wordWeight w := by
  change (∑ i : Vertex n ⊕ Vertex n, (Sum.elim (fun _ => b) w i).toNat) = _
  rw [Fintype.sum_sum_type]
  simp [vertex_card,wordWeight]

theorem flag_each_weight (n t : ℕ) (ht : t ≤ 2^n) :
    ∃ w : Vertex n → Bool, Flag n w ∧ wordWeight w = t := by
  induction n generalizing t with
  | zero =>
    have h : t = 0 ∨ t = 1 := by simp at ht; omega
    rcases h with rfl|rfl
    · exact ⟨_,.point false,rfl⟩
    · exact ⟨_,.point true,rfl⟩
  | succ n ih =>
    by_cases h : t ≤ 2^n
    · obtain ⟨w,hw,he⟩ := ih t h
      exact ⟨_,.step hw false, by simp [weight_step,he]⟩
    · have h' : t - 2^n ≤ 2^n := by rw [pow_succ] at ht; omega
      obtain ⟨w,hw,he⟩ := ih _ h'
      exact ⟨_,.step hw true, by rw [weight_step,he]; simp; omega⟩

end KovacsNagy.Local
end

section
open Set Filter Function Topology
namespace KovacsNagy
open Local

abbrev Map (k n : ℕ) := Space k →ᵃ[ZMod 2] Space n

instance (k n : ℕ) : Finite (Map k n) := Finite.of_injective
  (fun a : Map k n => (a : Space k → Space n)) (fun _ _ h => AffineMap.ext (congrFun h))

noncomputable instance (k n : ℕ) : Fintype (Map k n) := Fintype.ofFinite _

private def headBit {α : Type*} : α ⊕ α ≃ (ZMod 2 × α) where
  toFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by rintro (i|i) <;> simp
  right_inv := by
    rintro ⟨a,i⟩
    rcases ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a) with rfl|rfl <;> simp

def vertexEquiv : (n : ℕ) → Vertex n ≃ Space n
  | 0 => Equiv.ofUnique Unit (Fin 0 → ZMod 2)
  | n+1 => headBit.trans ((Equiv.prodCongr (Equiv.refl _) (vertexEquiv n)).trans
      (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 2)))

theorem space_card (n : ℕ) : Fintype.card (Space n) = 2^n := by
  simp [Space,ZMod.card]

def difference {k n : ℕ} (u : Space k) : Map k n →+ Space n where
  toFun a := a.linear u
  map_zero' := by simp
  map_add' a b := by simp

theorem difference_surjective {k n : ℕ} {u : Space k} (hu : u ≠ 0) :
    Surjective (difference (n := n) u) := by
  intro y
  have h : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨i,hi⟩ := h
  have hl : (u i) = 1 := ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi)
  let L : Space k →ₗ[ZMod 2] Space n :=
    (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin k => ZMod 2) i).smulRight y
  exact ⟨L.toAffineMap,by change u i • y = y; simp [hl]⟩

noncomputable def collisions {k : ℕ} (n : ℕ) (u : Space k) : Finset (Map k n) := by
  classical exact Finset.univ.filter fun a => a.linear u = 0

theorem collision_size {k n : ℕ} {u : Space k} (hu : u ≠ 0) :
    (collisions n u).card * 2^n = Fintype.card (Map k n) := by
  classical
  let d := difference (n := n) u
  have hs : d.range = ⊤ := AddMonoidHom.range_eq_top.mpr (difference_surjective hu)
  have idx : d.ker.index = 2^n := by
    rw [AddSubgroup.index_ker,hs,AddSubgroup.card_top,Nat.card_eq_fintype_card,space_card]
  have count : Nat.card d.ker = (collisions n u).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congrArg Finset.card
    ext a
    simp only [collisions,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  simpa only [count,idx,Nat.card_eq_fintype_card] using d.ker.card_mul_index

noncomputable def degenerate (k n : ℕ) : Finset (Map k n) := by
  classical exact Finset.univ.filter fun a => ¬ Injective a

theorem degenerate_size (k n : ℕ) :
    (degenerate k n).card * 2^n ≤ (2^k-1) * Fintype.card (Map k n) := by
  classical
  let I := (Finset.univ : Finset (Space k)).erase 0
  have hsub : degenerate k n ⊆ I.biUnion (collisions n) := by
    intro a ha
    have hh : ¬ Injective a := (Finset.mem_filter.mp ha).2
    simp only [Injective,not_forall] at hh
    obtain ⟨x,y,he,hxy⟩ := hh
    refine Finset.mem_biUnion.mpr ⟨x-y, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy,Finset.mem_univ _⟩, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(a.linearMap_vsub x y).trans (by simp [he])⟩
  have hI : I.card = 2^k-1 := by simp [I,Finset.card_erase_of_mem]
  calc _ ≤ (∑ u ∈ I, (collisions n u).card) * 2^n :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
       _ = _ := by rw [Finset.sum_mul,Finset.sum_const_nat (fun u hu =>
                                collision_size (Finset.ne_of_mem_erase hu)),hI]

noncomputable def occurrences {k n : ℕ} (S : Finset (Space n)) (w : Vertex k → Bool) :
    Finset (Map k n) := by
  classical exact Finset.univ.filter fun a => ∀ i, decide (a (vertexEquiv k i) ∈ S) = w i

noncomputable def frequency {k n : ℕ} (S : Finset (Space n)) (w : Vertex k → Bool) : ℝ :=
  ((occurrences S w).card:ℝ) / Fintype.card (Map k n)

theorem occurrence_weight {k n : ℕ} {S : Finset (Space n)} {w : Vertex k → Bool} {a : Map k n}
    (h : a ∈ occurrences S w) : weight S a = wordWeight w := by
  classical
  have h' := (Finset.mem_filter.mp h).2
  have eq := Fintype.sum_equiv (vertexEquiv k) (fun i => (w i).toNat)
    (fun v => if a v ∈ S then (1:ℕ) else 0) (by
      intro i; rw [← h' i]; by_cases hx : a (vertexEquiv k i) ∈ S <;> simp [hx])
  simpa [wordWeight,weight,Finset.sum_boole] using eq.symm

theorem frequency_bound {k n : ℕ} {S : Finset (Space n)} (w : Vertex k → Bool)
    (h : ∀ a : Map k n, Injective a → weight S a ≠ wordWeight w) :
    frequency S w ≤ ((2^k-1 : ℕ):ℝ)/(2:ℝ)^n := by
  classical
  have sub : occurrences S w ⊆ degenerate k n := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hi => h a hi (occurrence_weight ha)⟩
  have hh := (Nat.mul_le_mul_right (2^n) (Finset.card_le_card sub)).trans (degenerate_size k n)
  have hcard : (0:ℝ) < Fintype.card (Map k n) := by exact_mod_cast Fintype.card_pos
  apply (div_le_div_iff₀ hcard (by positivity)).mpr
  exact_mod_cast hh

end KovacsNagy
end

section
namespace KovacsNagy
def colour {G : Type*} (g : G → ℝ) (b : Bool) (x : G) : ℝ := if b then g x else 1-g x
end KovacsNagy
end

section
open Set Filter MeasureTheory Topology
namespace KovacsNagy
open Local

abbrev HC (r : ℕ) := ↥(cubeGroup filtration r 0)

instance (r : ℕ) : CompactSpace (HC r) :=
  isCompact_iff_compactSpace.mp (cubeGroup_closed filtration filtration_closed r 0).isCompact

noncomputable def wholeCompact (G : Type*) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩

noncomputable abbrev haarProb (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] :
    Measure G := Measure.addHaarMeasure (wholeCompact G)

instance haar_probability (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] :
    IsProbabilityMeasure (haarProb G) := ⟨Measure.addHaarMeasure_self (K₀ := wholeCompact G)⟩

noncomputable def statistic {r : ℕ} (g : Domain → ℝ) (w : Vertex r → Bool) : ℝ :=
  ∫ c : HC r, ∏ i, colour g (w i) (c.val i) ∂haarProb (HC r)

noncomputable def density {n : ℕ} (S : Finset (Space n)) : ℝ := (S.card:ℝ)/(2:ℝ)^n

end KovacsNagy
end

section
open Filter MeasureTheory Set Topology
namespace KovacsNagy
private theorem transfer_fixed {n : ℕ}
    (lift : C(Domain,(HC n))) (haarD : Measure (HC n)) (μ : Measure Domain) (haarG : Measure Domain)
    [IsFiniteMeasure haarD] [IsFiniteMeasure μ] [IsFiniteMeasure haarG]
    [haarD.IsAddLeftInvariant] [haarD.IsOpenPosMeasure] [haarG.IsAddLeftInvariant]
    [μ.InnerRegularCompactLTTop]
    (π : (Local.Vertex n) → (HC n) →+ Domain) (hπ : ∀ i, Continuous (π i))
    (hmarg : ∀ i, MeasurePreserving (fun x => π i (lift x)) μ haarG)
    (p : (Local.Vertex n) → Domain → ℝ) (hm : ∀ i, Measurable (p i)) (hb : ∀ i x, p i x ∈ Icc 0 1)
    (hz : (∫ x, ∏ i, p i (π i x) ∂haarD) = 0) :
    (∫ x, ∏ i, p i (π i (lift x)) ∂μ) = 0 := by
  classical
  let W (c : (HC n)) := ∏ i, p i (π i c)
  have hw : Measurable W := Finset.measurable_prod _ fun i _ => (hm i).comp (hπ i).measurable
  have hbW (c) : W c ∈ Icc 0 1 := ⟨Finset.prod_nonneg fun i _ => (hb i _).1,
    Finset.prod_le_one (fun i _ => (hb i _).1) (fun i _ => (hb i _).2)⟩
  let Φ (z : (HC n)) := ∫ x, W (z+lift x) ∂μ
  let e (i : (Local.Vertex n)) : C((HC n),C(Domain,Domain)) :=
    (⟨fun a : (HC n) × Domain => π i (a.1+lift a.2), (hπ i).comp (continuous_fst.add (lift.continuous.comp continuous_snd))⟩ :
      C((HC n) × Domain,Domain)).curry
  have hp (i z) : MeasurePreserving (e i z) μ haarG := by
    change MeasurePreserving (fun x => π i (z+lift x)) μ haarG
    simp only [map_add]
    exact (measurePreserving_add_left haarG (π i z)).comp (hmarg i)
  have hc : Continuous Φ := continuous_pattern p hm hb _ (fun i => (e i).continuous) hp
  have hi : Integrable (Function.uncurry (fun (z : (HC n)) (x : Domain) => W (z+lift x))) (haarD.prod μ) := by
    apply Integrable.of_bound (hw.comp (continuous_fst.add (lift.continuous.comp continuous_snd)).measurable).aestronglyMeasurable 1
    exact .of_forall fun a => by simpa [Real.norm_eq_abs, abs_of_nonneg (hbW _).1] using (hbW (a.1+lift a.2)).2
  have hzero : ∫ z, Φ z ∂haarD = 0 := by
    change (∫ z, ∫ x, W (z+lift x) ∂μ ∂haarD) = 0
    rw [integral_integral_swap hi]
    have hz' (x : Domain) : ∫ z, W (z+lift x) ∂haarD = 0 := by
      simpa only [add_comm _ (lift x)] using (integral_add_left_eq_self (μ := haarD) W (lift x)).trans hz
    simp_rw [hz']
    simp
  have hnn (z : (HC n)) : 0 ≤ Φ z := integral_nonneg (fun _ => (hbW _).1)
  have hae : Φ =ᵐ[haarD] 0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnn)
    hi.integral_prod_left).mp hzero
  have hall : Φ = 0 := (hc.ae_eq_iff_eq haarD continuous_const).mp hae
  simpa [Φ,W] using congrFun hall 0

end KovacsNagy
end

section
open Set MeasureTheory Filter Topology
namespace KovacsNagy
open Local
private theorem clopen_on_domain {n w} (hw : Flag n w)
    (g : Domain → ℝ) (hg : Measurable g) (hb : ∀ x, g x ∈ Icc 0 1)
    (hzero : statistic g w = 0) :
    ∃ B : Set Domain, IsClopen B ∧ g =ᵐ[haarProb Domain] B.indicator 1 := by
  let μ := haarProb Domain
  let η := haarProb (HC n)
  classical
  let p := colour g
  let A (b : Bool) := {x | 0 < p b x}
  have hm (b) : Measurable (p b) := by
    cases b
    · exact measurable_const.sub hg
    · exact hg
  have hA (b) : MeasurableSet (A b) := measurableSet_lt measurable_const (hm b)
  have hb' (b x) : p b x ∈ Icc 0 1 := by
    cases b
    · change 0 ≤ 1-g x ∧ 1-g x ≤ 1
      have h := hb x
      exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
    · exact hb x
  let ρ (b : Bool) := μ.restrict (A b)
  have sep : Disjoint (ρ false).support (ρ true).support := by
    apply Set.disjoint_left.mpr
    intro z hz0 hz1
    have hz (b) (W : Set Domain) (hW : IsOpen W) (hzw : z ∈ W) : 0 < μ (W ∩ A b) := by
      have hz' : z ∈ (ρ b).support := by cases b <;> assumption
      rw [Measure.support_eq_forall_isOpen] at hz'
      simpa [ρ,Measure.restrict_apply hW.measurableSet] using hz' W hzw hW
    obtain ⟨s,_,hs,hpos⟩ := realize μ A hA hz hw univ isOpen_univ (mem_univ _) univ univ_mem
    let lift : C(Domain,cubeGroup filtration n 0) :=
      ⟨fun x => ⟨fun i => s i + x, adm_add filtration n 0 (shape_admissible filtration (filtration_full 1 (by decide)) hs)
        (constant_admissible n 0 (filtration_full 0 (by decide) ▸ AddSubgroup.mem_top x))⟩,
        (continuous_pi (fun i => continuous_const.add continuous_id)).subtype_mk _⟩
    let π (i : Vertex n) : cubeGroup filtration n 0 →+ Domain :=
      { toFun := fun c => c.val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have he (i) : Continuous (π i) := (continuous_apply i).comp continuous_subtype_val
    let : SecondCountableTopology (cubeGroup filtration n 0) :=
      (Topology.IsEmbedding.subtypeVal (p := fun x : Vertex n → Domain => x ∈ cubeGroup filtration n 0)).secondCountableTopology
    have hnil := transfer_fixed lift η μ μ π he (fun i => measurePreserving_add_left μ (s i))
      (fun i => p (w i)) (fun i => hm (w i)) (fun i => hb' (w i)) hzero
    let f (x : Domain) := ∏ i, p (w i) (s i + x)
    change ∫ x, f x ∂μ = 0 at hnil
    have hn (x) : 0 ≤ f x := Finset.prod_nonneg (fun i _ => (hb' (w i) _).1)
    have hint : Integrable f μ := by
      apply Integrable.of_bound (Finset.measurable_prod _ (fun i _ =>
        (hm (w i)).comp (measurable_const_add _))).aestronglyMeasurable 1
      exact .of_forall fun x => by
        change ‖f x‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
        exact Finset.prod_le_one (fun i _ => (hb' (w i) _).1) (fun i _ => (hb' (w i) _).2)
    apply (ne_of_gt ((integral_pos_iff_support_of_nonneg_ae (.of_forall hn) hint).mpr ?_)) hnil
    exact lt_of_lt_of_le hpos (measure_mono (fun x hx => ne_of_gt (Finset.prod_pos (fun i _ => hx.2 i))))
  have cover : (ρ false).support ∪ (ρ true).support = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra hx
    have ⟨U,hU,hu⟩ := Measure.notMem_support_iff_exists.mp (fun h => hx (Or.inl h))
    have ⟨V,hV,hv⟩ := Measure.notMem_support_iff_exists.mp (fun h => hx (Or.inr h))
    obtain ⟨W,hW,hwo,hxW⟩ := mem_nhds_iff.mp (inter_mem hU hV)
    have null₀ : μ (W ∩ A false) = 0 := by
      rw [← Measure.restrict_apply hwo.measurableSet]
      exact measure_mono_null (fun x hx => (hW hx).1) hu
    have null₁ : μ (W ∩ A true) = 0 := by
      rw [← Measure.restrict_apply hwo.measurableSet]
      exact measure_mono_null (fun x hx => (hW hx).2) hv
    have hsub : W ⊆ (W ∩ A false) ∪ (W ∩ A true) := by
      intro y hy
      by_cases h : 0 < g y
      · exact Or.inr ⟨hy,h⟩
      · exact Or.inl ⟨hy,show 0 < 1-g y by linarith⟩
    exact (hwo.measure_pos μ ⟨x,hxW⟩).ne' (measure_mono_null hsub (measure_union_null null₀ null₁))
  let B := (ρ true).support
  have heq : (ρ false).support = Bᶜ := by
    ext x
    have hx : x ∈ (ρ false).support ∪ B := cover.symm ▸ mem_univ x
    exact ⟨fun h h' => Set.disjoint_left.mp sep h h',fun h' => hx.resolve_right h'⟩
  have hcl : IsClopen B := ⟨Measure.isClosed_support,
    isClosed_compl_iff.mp (heq ▸ Measure.isClosed_support)⟩
  refine ⟨B,hcl,?_⟩
  have hn (b) : μ ((ρ b).supportᶜ ∩ A b) = 0 := by
    rw [← Measure.restrict_apply (Measure.isClosed_support.isOpen_compl.measurableSet)]
    exact Measure.measure_compl_support
  have ha0 := compl_mem_ae_iff.mpr (hn false)
  have ha1 := compl_mem_ae_iff.mpr (hn true)
  filter_upwards [ha0,ha1] with x h0 h1
  by_cases h : x ∈ B
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    have hnf : x ∉ (ρ false).support := fun hh => Set.disjoint_left.mp sep hh h
    have hle : ¬ 0 < 1-g x := fun hh => h0 ⟨hnf,hh⟩
    exact le_antisymm (hb x).2 (by linarith)
  · rw [Set.indicator_of_notMem h]
    have hle : ¬ 0 < g x := fun hh => h1 ⟨h,hh⟩
    exact le_antisymm (le_of_not_gt hle) (hb x).1

end KovacsNagy
end

section
open Set Filter MeasureTheory Topology
namespace KovacsNagy
open Local


def BinaryRepresentation : Prop :=
  ∀ (d : ℕ → ℕ) (S : (j : ℕ) → Finset (Space (d j))), Tendsto d atTop atTop →
    ∃ (φ : ℕ → ℕ) (g : Domain → ℝ), StrictMono φ ∧ Measurable g ∧
      (∀ x, g x ∈ Icc 0 1) ∧
      Tendsto (fun j => density (S (φ j))) atTop (𝓝 (∫ x, g x ∂haarProb Domain)) ∧
      ∀ (r : ℕ) (w : Vertex r → Bool),
        Tendsto (fun j => frequency (S (φ j)) w) atTop (𝓝 (statistic g w))

theorem missing_flag_mean_dyadic {n w} (hw : Flag n w) {g : Domain → ℝ}
    (hg : Measurable g) (hb : ∀ x, g x ∈ Icc 0 1) (hz : statistic g w = 0) :
    (∫ x, g x ∂haarProb Domain) ∈ dyadics := by
  obtain ⟨A,hA,he⟩ := clopen_on_domain hw g hg hb hz
  rw [integral_congr_ae he, integral_indicator_one hA.2.measurableSet]
  exact clopen_dyadic _ hA

theorem dyadic_of_vanishing_flag (R : BinaryRepresentation) {n w} (hw : Flag n w)
    {d : ℕ → ℕ} (S : (j : ℕ) → Finset (Space (d j))) (hd : Tendsto d atTop atTop)
    {α : ℝ} (ha : Tendsto (fun j => density (S j)) atTop (𝓝 α))
    (hzero : Tendsto (fun j => frequency (S j) w) atTop (𝓝 0)) : α ∈ dyadics := by
  obtain ⟨φ,g,hφ,hg,hb,hmean,hwords⟩ := R d S hd
  have h1 := tendsto_nhds_unique hmean (ha.comp hφ.tendsto_atTop)
  have h2 := tendsto_nhds_unique (hwords n w) (hzero.comp hφ.tendsto_atTop)
  exact h1 ▸ missing_flag_mean_dyadic hw hg hb h2

theorem exceptional_vanish (R : BinaryRepresentation) (k t : ℕ) (ht : t ≤ 2^k) :
    Tendsto (fun n => ((exceptional n k t).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0) := by
  let E := fun n => exceptional n k t
  apply grid_vanishing E (fun _ _ h => (mem_exceptional.mp h).1)
  apply (Set.countable_range (fun p : ℕ × ℕ => (p.1:ℝ)/2^p.2)).mono
  intro α hα
  have hchoose (j : ℕ) := hα (ε := ((2:ℝ)⁻¹)^j) (by positivity) j
  choose d hd m hm hdist using hchoose
  have hdim := tendsto_atTop_mono hd tendsto_id
  have hex (j : ℕ) : ∃ S : Finset (Space (d j)), S.card = m j ∧
      ∀ a : Map k (d j), Function.Injective a → weight S a ≠ t := by
    have hf := (mem_exceptional.mp (hm j)).2
    simpa [Forces,not_forall] using hf
  choose S hsize hbad using hex
  obtain ⟨w,hw,hwt⟩ := flag_each_weight k t ht
  apply dyadic_of_vanishing_flag R hw S hdim
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num))
    intro j
    simpa [Real.dist_eq,abs_sub_comm,density,hsize] using (hdist j).le
  · have hdec := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).comp hdim
    apply squeeze_zero (fun j => by unfold frequency; positivity)
      (fun j => frequency_bound w (by simpa [hwt] using hbad j))
    simpa [Function.comp_def,div_eq_mul_inv,inv_pow] using hdec.const_mul ((2^k-1:ℕ):ℝ)

end KovacsNagy
end

section
open Set Filter Function Topology MeasureTheory
namespace KovacsNagy
open Local

noncomputable def pullback {X Y : Type*} [Fintype X] (f : X → Y) (A : Finset Y) : Finset X := by
  classical exact Finset.univ.filter (fun x => f x ∈ A)

@[simp] theorem mem_pullback {X Y : Type*} [Fintype X] {f : X → Y} {A : Finset Y} {x : X} :
    x ∈ pullback f A ↔ f x ∈ A := by classical simp [pullback]

theorem uniform_pullback {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    (q : X →+ Y) (hs : Surjective q) (A : Finset Y) :
    ((pullback q A).card:ℝ)/Fintype.card X = (A.card:ℝ)/Fintype.card Y := by
  classical
  let lift := surjInv hs
  have hl (y) : q (lift y) = y := rightInverse_surjInv hs y
  let e : ↥(pullback q A) ≃ ↥A × q.ker :=
    { toFun := fun x => (⟨q x,mem_pullback.mp x.2⟩,
                          ⟨x-lift (q x), by simp [AddMonoidHom.mem_ker,hl]⟩)
      invFun := fun b => ⟨b.2.val + lift b.1, mem_pullback.mpr (by
        rw [map_add,hl,(AddMonoidHom.mem_ker.mp b.2.2),zero_add]; exact b.1.2)⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨y,k⟩
        apply Prod.ext <;> apply Subtype.ext <;>
          simp [map_add,hl,AddMonoidHom.mem_ker.mp k.2] }
  have hcount := Fintype.card_congr e
  simp only [Fintype.card_coe,Fintype.card_prod] at hcount
  have htot := q.ker.index_mul_card
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,AddSubgroup.card_top] at htot
  simp only [Nat.card_eq_fintype_card] at htot
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card X:ℝ) ≠ 0)
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card Y:ℝ) ≠ 0),hcount,← htot]
  push_cast
  ring

def project {n N : ℕ} (h : n ≤ N) : Space N →ₗ[ZMod 2] Space n :=
  LinearMap.funLeft _ _ (Fin.castLE h)

theorem project_surj {n N : ℕ} (h : n ≤ N) : Surjective (project h) :=
  (Fin.castLE_injective h).surjective_comp_right

def post {r n N : ℕ} (h : n ≤ N) : Map r N →+ Map r n where
  toFun a := (project h).toAffineMap.comp a
  map_zero' := by ext x i; rfl
  map_add' := by intro a b; ext x i; rfl

theorem post_surj {r n N : ℕ} (h : n ≤ N) : Surjective (post (r := r) h) := by
  obtain ⟨g,hg⟩ := (project h).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (project_surj h))
  intro a
  refine ⟨g.toAffineMap.comp a,AffineMap.ext (fun x => ?_)⟩
  exact congrArg (fun L : Space n →ₗ[ZMod 2] Space n => L (a x)) hg

theorem density_padding {n N : ℕ} (h : n ≤ N) (A : Finset (Space n)) :
    density (pullback (project h) A) = density A := by
  change density (pullback (project h).toAddMonoidHom A) = density A
  simpa only [density,space_card,Nat.cast_pow,Nat.cast_ofNat] using
    uniform_pullback (project h).toAddMonoidHom (project_surj h) A

theorem frequency_padding {r n N : ℕ} (h : n ≤ N) (A : Finset (Space n)) (w : Vertex r → Bool) :
    frequency (pullback (project h) A) w = frequency A w := by
  classical
  have he : occurrences (pullback (project h) A) w = pullback (post h) (occurrences A w) := by
    ext a
    simp [occurrences,post,AffineMap.comp_apply]
    rfl
  unfold frequency
  rw [he]
  exact uniform_pullback (post h) (post_surj h) _

end KovacsNagy
end

section
open Set Filter Function Topology MeasureTheory
namespace KovacsNagy
open Local

abbrev Observation := Option (Σ r : ℕ, Vertex r → Bool)

noncomputable def observe {n : ℕ} (S : Finset (Space n)) : Observation → ℝ
  | none => density S
  | some ⟨_,w⟩ => frequency S w

theorem observe_bounds {n : ℕ} (S : Finset (Space n)) (o : Observation) :
    observe S o ∈ Icc 0 1 := by
  classical
  cases o with
  | none =>
    change 0 ≤ (S.card:ℝ)/2^n ∧ (S.card:ℝ)/2^n ≤ 1
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast (space_card n ▸ S.card_le_univ)
  | some o =>
    rcases o with ⟨k,w⟩
    change 0 ≤ frequency S w ∧ frequency S w ≤ 1
    have hc : (0:ℝ) < Fintype.card (Map k n) := by exact_mod_cast Fintype.card_pos
    exact ⟨by unfold frequency; positivity,(div_le_one hc).mpr (by exact_mod_cast (occurrences S w).card_le_univ)⟩


def ConvergentSequenceRepresentation : Prop := ∀ (A : (n : ℕ) → Finset (Space n)),
    (∀ o, ∃ l : ℝ, Tendsto (fun n => observe (A n) o) atTop (𝓝 l)) →
    ∃ g : Domain → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc 0 1) ∧
      Tendsto (fun n => density (A n)) atTop (𝓝 (∫ x, g x ∂haarProb Domain)) ∧
      ∀ r (w : Vertex r → Bool), Tendsto (fun n => frequency (A n) w) atTop (𝓝 (statistic g w))

private def idx (d : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun j => d j ≤ n) n

private theorem idx_limit {d : ℕ → ℕ} (hd : StrictMono d) : Tendsto (idx d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (d j)] with n hn
  exact Nat.le_findGreatest ((hd.id_le j).trans hn) hn

private noncomputable def padded {d : ℕ → ℕ} (S : (j : ℕ) → Finset (Space (d j))) (n : ℕ) :
    Finset (Space n) :=
  if h : d (idx d n) ≤ n then pullback (project h) (S (idx d n)) else ∅

private theorem obs_pad {d : ℕ → ℕ} (S : (j : ℕ) → Finset (Space (d j))) (o : Observation) :
    (fun n => observe (padded S n) o) =ᶠ[atTop] (fun n => observe (S (idx d n)) o) := by
  filter_upwards [eventually_ge_atTop (d 0)] with n hn
  have hle : d (idx d n) ≤ n := Nat.findGreatest_spec (P := fun j => d j ≤ n) (Nat.zero_le n) hn
  rw [padded,dif_pos hle]
  cases o with
  | none => exact density_padding _ _
  | some o => exact frequency_padding _ _ _


theorem compactness_of_convergent_representation (H : ConvergentSequenceRepresentation) :
    BinaryRepresentation := by
  classical
  intro d S hd
  obtain ⟨ψ,hψ,hinc⟩ := strictMono_subseq_of_tendsto_atTop hd
  let a (j : ℕ) (o : Observation) : Icc (0:ℝ) 1 := ⟨observe (S (ψ j)) o,observe_bounds _ _⟩
  obtain ⟨l,θ,hθ,hdiag⟩ := CompactSpace.tendsto_subseq a
  let φ := ψ ∘ θ
  let e := d ∘ φ
  have hφ : StrictMono φ := hψ.comp hθ
  have he : StrictMono e := hinc.comp hθ
  let B (j : ℕ) : Finset (Space (e j)) := S (φ j)
  have seq (o : Observation) : Tendsto (fun j => observe (B j) o) atTop (𝓝 (l o).val) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_apply o).tendsto _ |>.comp hdiag)
  have lim (o : Observation) : Tendsto (fun n => observe (padded B n) o) atTop (𝓝 (l o).val) :=
    ((seq o).comp (idx_limit he)).congr' (obs_pad B o).symm
  obtain ⟨g,hg,hb,hm,hw⟩ := H (padded B) (fun o => ⟨_, lim o⟩)
  refine ⟨φ,g,hφ,hg,hb,?_,?_⟩
  · have h := tendsto_nhds_unique (lim none) hm
    exact h ▸ seq none
  · intro r w
    have h := tendsto_nhds_unique (lim (some ⟨r,w⟩)) (hw r w)
    exact h ▸ seq (some ⟨r,w⟩)

end KovacsNagy
end

section
open Set Function MeasureTheory Filter Topology
namespace KovacsNagy
open Local

theorem vertex_marginal {r : ℕ} (i : Vertex r) :
    MeasurePreserving (fun c : HC r => c.val i) (haarProb (HC r)) (haarProb Domain) := by
  let e : HC r →+ Domain := ⟨⟨fun c => c.val i,rfl⟩,fun _ _ => rfl⟩
  have he : Continuous e := (continuous_apply i).comp continuous_subtype_val
  have hs : Surjective e := fun x => ⟨⟨fun _ => x,constant_admissible r 0
    (filtration_full 0 (by decide) ▸ AddSubgroup.mem_top x)⟩,rfl⟩
  let : ((haarProb (HC r)).map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ e he hs
  let : IsProbabilityMeasure ((haarProb (HC r)).map e) := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  exact ⟨he.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ((haarProb (HC r)).map e) _⟩

end KovacsNagy
end

section
open Set Filter Function Topology MeasureTheory
namespace KovacsNagy
open Local

noncomputable def observedWord {n k : ℕ} (S : Finset (Space n)) (a : Map k n) (i : Vertex k) : Bool := by
  classical exact decide (a (vertexEquiv k i) ∈ S)

noncomputable def eventFrequency {n k : ℕ} (S : Finset (Space n)) (E : Finset (Vertex k → Bool)) : ℝ := by
  classical exact ((Finset.univ.filter (fun a : Map k n => observedWord S a ∈ E)).card:ℝ) / Fintype.card (Map k n)

theorem event_sum {n k : ℕ} (S : Finset (Space n)) (E : Finset (Vertex k → Bool)) :
    eventFrequency S E = ∑ w ∈ E, frequency S w := by
  classical
  have mem (w : Vertex k → Bool) (a : Map k n) : a ∈ occurrences S w ↔ observedWord S a = w := by
    simp [occurrences,observedWord,funext_iff]
  have union_eq : Finset.univ.filter (fun a : Map k n => observedWord S a ∈ E) =
      E.biUnion (occurrences S) := by ext a; simp [mem]
  have disj : (↑E : Set (Vertex k → Bool)).PairwiseDisjoint (occurrences S) := by
    intro w _ v _ h
    exact Finset.disjoint_left.mpr fun a hw hv => h ((mem w a).mp hw |>.symm.trans ((mem v a).mp hv))
  simp only [eventFrequency,union_eq,Finset.card_biUnion disj,Nat.cast_sum,Finset.sum_div,frequency]

theorem density_at_vertex {n : ℕ} (S : Finset (Space n)) :
    frequency S (fun _ : Vertex 0 => true) = density S := by
  classical
  let v := vertexEquiv 0 ()
  let e : Map 0 n →+ Space n := ⟨⟨fun a => a v,rfl⟩,fun _ _ => rfl⟩
  have hs : Surjective e := fun y => ⟨AffineMap.const _ _ y,rfl⟩
  have he : occurrences S (fun _ : Vertex 0 => true) = pullback e S := by
    ext a
    simp only [occurrences,Finset.mem_filter,Finset.mem_univ,true_and,mem_pullback,decide_eq_true_eq]
    exact ⟨fun h => h (),fun h i => by cases i; exact h⟩
  simpa only [frequency,he,density,space_card,Nat.cast_pow,Nat.cast_ofNat] using uniform_pullback e hs S

theorem mean_at_vertex {g : Domain → ℝ} (hg : Measurable g) :
    statistic g (fun _ : Vertex 0 => true) = ∫ x, g x ∂haarProb Domain := by
  let h := vertex_marginal (r := 0) ()
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]
  unfold statistic
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro c
  change (∏ i : Unit, g (c.val i)) = g (c.val ())
  simp


def BooleanCubeRepresentation : Prop := ∀ A : (n : ℕ) → Finset (Space n),
    (∀ k (E : Finset (Vertex k → Bool)), ∃ l : ℝ,
      Tendsto (fun n => eventFrequency (A n) E) atTop (𝓝 l)) →
    ∃ g : Domain → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc 0 1) ∧
      ∀ k (w : Vertex k → Bool), Tendsto (fun n => frequency (A n) w) atTop (𝓝 (statistic g w))

theorem sequence_of_boolean (R : BooleanCubeRepresentation) : ConvergentSequenceRepresentation := by
  classical
  intro A h
  obtain ⟨g,hg,hb,hw⟩ := R A (by
    intro k E
    choose ℓ hℓ using fun w : Vertex k → Bool => h (some ⟨k,w⟩)
    refine ⟨∑ w ∈ E, ℓ w,?_⟩
    simp only [event_sum]
    exact tendsto_finsetSum _ fun w _ => hℓ w)
  refine ⟨g,hg,hb,?_,hw⟩
  simpa only [density_at_vertex, mean_at_vertex hg] using hw 0 (fun _ => true)

end KovacsNagy
end

section
open Set Filter Function MeasureTheory Topology
namespace KovacsNagy
open Local

def lower (n : ℕ) : HC (n+1) →+ HC n where
  toFun c := ⟨fun i => c.val (Sum.inl i),c.prop.1⟩
  map_add' _ _ := rfl
  map_zero' := rfl

theorem lower_continuous (n : ℕ) : Continuous (lower n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (Sum.inl i)).comp (continuous_subtype_val (p := fun c => c ∈ cubeGroup filtration (n+1) 0))

theorem lower_surj (n : ℕ) : Surjective (lower n) := by
  intro c
  refine ⟨⟨Sum.elim c.val c.val, c.prop, ?_⟩,rfl⟩
  convert adm_zero filtration n 1 using 1
  funext i
  change c.val i-c.val i=0
  simp

private theorem lift_coordinate (n : ℕ) {C : ℕ → Type*} (p : ∀ k, C (k+1) → C k)
    (hp : ∀ k, Surjective (p k)) (x : C n) :
    ∃ s : (k : ℕ) → C k, (∀ k, p k (s (k+1)) = s k) ∧ s n = x := by
  induction n generalizing C with
  | zero =>
    let s : (k : ℕ) → C k := fun k => Nat.rec (motive := C) x (fun j y => surjInv (hp j) y) k
    exact ⟨s,fun k => rightInverse_surjInv (hp k) (s k),rfl⟩
  | succ n ih =>
    obtain ⟨s,hs,hx⟩ := ih (C := fun k => C (k+1)) (fun k => p (k+1)) (fun k => hp (k+1)) x
    let s' : (k : ℕ) → C k := fun k => Nat.casesOn (motive := C) k (p 0 (s 0)) s
    exact ⟨s', fun k => by cases k with | zero => rfl | succ k => exact hs k, hx⟩

def cubeTower : AddSubgroup ((k : ℕ) → HC k) where
  carrier := {s | ∀ k, lower k (s (k+1)) = s k}
  zero_mem' := fun _ => rfl
  add_mem' := fun {_ _} hx hy k => (map_add (lower k) _ _).trans (congrArg₂ (·+·) (hx k) (hy k))
  neg_mem' := fun {_} hx k => (map_neg (lower k) _).trans (congrArg Neg.neg (hx k))

instance : CompactSpace cubeTower := by
  apply isCompact_iff_compactSpace.mp
  have he : (cubeTower : Set ((k : ℕ) → HC k)) = ⋂ k, {s | lower k (s (k+1)) = s k} := by
    ext s; simp only [Set.mem_iInter,Set.mem_ofPred_eq]; rfl
  rw [he]
  exact (isClosed_iInter fun k => isClosed_eq ((lower_continuous k).comp (continuous_apply (k+1))) (continuous_apply k)).isCompact

noncomputable instance : MeasurableSpace cubeTower := borel _
instance : BorelSpace cubeTower := ⟨rfl⟩

def restrictCube (r : ℕ) : cubeTower →+ HC r where
  toFun s := s.val r
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cubeTower_marginal (r : ℕ) :
    MeasurePreserving (restrictCube r) (haarProb cubeTower) (haarProb (HC r)) := by
  let e := restrictCube r
  have hs : Surjective e := by
    intro x
    obtain ⟨s,hs,hx⟩ := lift_coordinate r (fun k => lower k) lower_surj x
    exact ⟨⟨s,hs⟩,hx⟩
  have hc : Continuous e := (continuous_apply r).comp continuous_subtype_val
  let : ((haarProb cubeTower).map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ e hc hs
  let : IsProbabilityMeasure ((haarProb cubeTower).map e) := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  exact ⟨hc.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ((haarProb cubeTower).map e) _⟩

noncomputable def towerStatistic {r : ℕ} (g : Domain → ℝ) (w : Vertex r → Bool) : ℝ :=
  ∫ s : cubeTower, ∏ i, colour g (w i) ((restrictCube r s).val i) ∂haarProb cubeTower

theorem towerStatistic_eq {g : Domain → ℝ} (hg : Measurable g) {r : ℕ} (w : Vertex r → Bool) :
    towerStatistic g w = statistic g w := by
  let h := cubeTower_marginal r
  unfold statistic
  rw [← h.map_eq,integral_map h.measurable.aemeasurable]
  · rfl
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    have hm := hg.comp (((continuous_apply i).comp
      (continuous_subtype_val (p := fun c => c ∈ cubeGroup filtration r 0))).measurable)
    cases w i
    · exact measurable_const.sub hm
    · exact hm


def CGSBinary : Prop := ∀ A : (n : ℕ) → Finset (Space n),
    (∀ k (E : Finset (Vertex k → Bool)), ∃ l : ℝ,
      Tendsto (fun n => eventFrequency (A n) E) atTop (𝓝 l)) →
    ∃ g : Domain → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc 0 1) ∧
      ∀ k (w : Vertex k → Bool), Tendsto (fun n => frequency (A n) w) atTop (𝓝 (towerStatistic g w))

theorem boolean_of_CGS (H : CGSBinary) : BooleanCubeRepresentation := by
  intro A h
  obtain ⟨g,hg,hb,hw⟩ := H A h
  exact ⟨g,hg,hb,fun k w => (towerStatistic_eq hg w) ▸ hw k w⟩

end KovacsNagy
end

section
open Set Function MeasureTheory Filter Topology
namespace KovacsNagy
open Local


def axes : (n : ℕ) → Vertex n → Finset ℕ
  | 0, _ => ∅
  | n+1, .inl v => axes n v
  | n+1, .inr v => insert n (axes n v)

def truncateAxes : (n : ℕ) → Finset ℕ → Vertex n
  | 0, _ => ()
  | n+1, S => if n ∈ S then .inr (truncateAxes n S) else .inl (truncateAxes n S)

theorem truncate_yes (n : ℕ) (S : Finset ℕ) (h : n ∈ S) :
    truncateAxes (n+1) S = Sum.inr (α := Vertex n) (truncateAxes n S) := if_pos h
theorem truncate_no (n : ℕ) (S : Finset ℕ) (h : n ∉ S) :
    truncateAxes (n+1) S = Sum.inl (β := Vertex n) (truncateAxes n S) := if_neg h

theorem axes_lt {n : ℕ} (v : Vertex n) {i : ℕ} (hi : i ∈ axes n v) : i < n := by
  induction n with
  | zero => simp [axes] at hi
  | succ n ih =>
    cases v with
    | inl w => exact Nat.lt_succ_of_lt (ih w hi)
    | inr w =>
      rcases Finset.mem_insert.mp hi with rfl|hh
      · omega
      · exact Nat.lt_succ_of_lt (ih w hh)

theorem prefix_agree (n : ℕ) (A B : Finset ℕ) (h : ∀ i < n, i ∈ A ↔ i ∈ B) :
    truncateAxes n A = truncateAxes n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [truncateAxes,h n (Nat.lt_succ_self _),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem prefix_axes (n : ℕ) (v : Vertex n) : truncateAxes n (axes n v) = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    cases v with
    | inl w => exact (truncate_no n _ (fun h => (Nat.lt_irrefl n) (axes_lt w h))).trans (congrArg Sum.inl (ih w))
    | inr w =>
      have h : truncateAxes n (insert n (axes n w)) = truncateAxes n (axes n w) :=
        prefix_agree n _ _ (fun i hi => by simp [ne_of_lt hi])
      exact (truncate_yes n _ (Finset.mem_insert_self ..)).trans (congrArg Sum.inr (h.trans (ih w)))

theorem mem_axes_prefix (n : ℕ) (S : Finset ℕ) (i : ℕ) : i ∈ axes n (truncateAxes n S) ↔ i < n ∧ i ∈ S := by
  induction n with
  | zero => simp [axes]
  | succ n ih =>
    by_cases h : n ∈ S
    · rw [truncate_yes n S h]
      change i ∈ insert n (axes n (truncateAxes n S)) ↔ _
      rw [Finset.mem_insert,ih]
      by_cases e : i = n
      · subst i; simp [h]
      · have hn : i < n+1 ↔ i < n := by omega
        simp [e,hn]
    · rw [truncate_no n S h]
      change i ∈ axes n (truncateAxes n S) ↔ _
      rw [ih]
      by_cases e : i = n
      · subst i; simp [h]
      · have hn : i < n+1 ↔ i < n := by omega
        simp [hn]

def height (S : Finset ℕ) : ℕ := S.sup Nat.succ

theorem axes_height (S : Finset ℕ) : axes (height S) (truncateAxes (height S) S) = S := by
  ext i
  rw [mem_axes_prefix,and_iff_right_iff_imp]
  exact fun hi => Finset.le_sup (f := Nat.succ) hi

def infiniteGroup : AddSubgroup (Finset ℕ → Domain) where
  carrier := {c | ∀ n, admissible filtration n 0 (fun v => c (axes n v))}
  zero_mem' := fun n => adm_zero filtration n 0
  add_mem' := fun ha hb n => adm_add filtration n 0 (ha n) (hb n)
  neg_mem' := fun ha n => adm_neg filtration n 0 (ha n)

noncomputable def encodeInfinite : infiniteGroup →+ cubeTower where
  toFun c := ⟨fun n => ⟨fun v => c.val (axes n v),c.prop n⟩,fun _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def readTower (s : cubeTower) (S : Finset ℕ) := (s.val (height S)).val (truncateAxes (height S) S)

theorem stabilized (s : cubeTower) (S : Finset ℕ) {n m : ℕ} (hn : height S ≤ n) (hnm : n ≤ m) :
    (s.val m).val (truncateAxes m S) = (s.val n).val (truncateAxes n S) := by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have hnot : m ∉ S := fun hm => by
      have HH : m+1 ≤ height S := Finset.le_sup (f := Nat.succ) hm
      omega
    rw [truncate_no m S hnot]
    have eq := congrArg (fun c : HC m => c.val (truncateAxes m S)) (s.prop m)
    exact eq.trans ih

theorem decode_axes (s : cubeTower) (n : ℕ) (v : Vertex n) : readTower s (axes n v) = (s.val n).val v := by
  have h : height (axes n v) ≤ n := Finset.sup_le fun i hi => axes_lt v hi
  unfold readTower
  simpa only [prefix_axes] using (stabilized s _ (le_refl _) h).symm

def decodeInfinite : cubeTower →+ infiniteGroup where
  toFun s := ⟨readTower s, fun n => by simp only [decode_axes]; exact (s.val n).prop⟩
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def cubeIdentification : infiniteGroup ≃ₜ cubeTower where
  toFun := encodeInfinite
  invFun := decodeInfinite
  left_inv c := Subtype.ext (funext (fun S => congrArg c.val (axes_height S)))
  right_inv s := Subtype.ext (funext (fun n => Subtype.ext (funext (decode_axes s n))))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (axes n i)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro S
    exact (continuous_apply (truncateAxes (height S) S)).comp
      (continuous_subtype_val.comp ((continuous_apply (height S)).comp continuous_subtype_val))

instance : CompactSpace infiniteGroup := cubeIdentification.symm.compactSpace
noncomputable instance : MeasurableSpace infiniteGroup := borel _
instance : BorelSpace infiniteGroup := ⟨rfl⟩

theorem encode_haar : MeasurePreserving encodeInfinite (haarProb infiniteGroup) (haarProb cubeTower) := by
  have hc : Continuous encodeInfinite := cubeIdentification.continuous
  let : ((haarProb infiniteGroup).map encodeInfinite).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ _ hc cubeIdentification.surjective
  let : IsProbabilityMeasure ((haarProb infiniteGroup).map encodeInfinite) :=
    Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  exact ⟨hc.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ((haarProb infiniteGroup).map encodeInfinite) _⟩

noncomputable def infiniteStatistic {k : ℕ} (g : Domain → ℝ) (w : Vertex k → Bool) : ℝ :=
  ∫ c : infiniteGroup, ∏ v, colour g (w v) (c.val (axes k v)) ∂haarProb infiniteGroup

theorem infiniteStatistic_eq {g : Domain → ℝ} (hg : Measurable g) {k : ℕ} (w : Vertex k → Bool) :
    infiniteStatistic g w = towerStatistic g w := by
  unfold towerStatistic
  rw [← encode_haar.map_eq,integral_map encode_haar.measurable.aemeasurable]
  · rfl
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    have h : Continuous (fun s : cubeTower => (restrictCube k s).val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp ((continuous_apply k).comp continuous_subtype_val))
    cases w i
    · exact measurable_const.sub (hg.comp h.measurable)
    · exact hg.comp h.measurable


def CGSBooleanLimitDomain : Prop := ∀ A : (n : ℕ) → Finset (Space n),
    (∀ k (E : Finset (Vertex k → Bool)), ∃ l : ℝ,
      Tendsto (fun n => eventFrequency (A n) E) atTop (𝓝 l)) →
    ∃ g : Domain → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc 0 1) ∧
      ∀ k (w : Vertex k → Bool), Tendsto (fun n => frequency (A n) w) atTop (𝓝 (infiniteStatistic g w))

theorem CGS_of_limit_domain (H : CGSBooleanLimitDomain) : CGSBinary := by
  intro A h
  obtain ⟨g,hg,hb,hw⟩ := H A h
  exact ⟨g,hg,hb,fun k w => (infiniteStatistic_eq hg w) ▸ hw k w⟩

end KovacsNagy
end

section
open Filter Topology
namespace KovacsNagy

noncomputable def forcingSizes (n k t : ℕ) : Finset ℕ := by
  classical exact (Finset.range (2^n+1)).filter fun m => Forces n k m t

noncomputable def rho (n k t : ℕ) : ℝ := ((forcingSizes n k t).card:ℝ) / (2:ℝ)^n

theorem rho_identity (n k t : ℕ) : rho n k t =
    1 + ((2:ℝ)⁻¹)^n - ((exceptional n k t).card:ℝ)/(2:ℝ)^n := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range (2^n+1)) (fun m => Forces n k m t)
  change (forcingSizes n k t).card + (exceptional n k t).card = _ at hc
  rw [Finset.card_range] at hc
  have hr : ((forcingSizes n k t).card:ℝ) + (exceptional n k t).card = (2:ℝ)^n+1 := by exact_mod_cast hc
  unfold rho
  rw [inv_pow]
  field_simp
  linarith only [hr]


theorem rho_tends_to_one (H : CGSBinary) (k t : ℕ) (ht : t ≤ 2^k) :
    Tendsto (fun n => rho n k t) atTop (𝓝 1) := by
  have hz := exceptional_vanish (compactness_of_convergent_representation (sequence_of_boolean (boolean_of_CGS H))) k t ht
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
  simp only [rho_identity]
  simpa only [add_zero,sub_zero] using ((tendsto_const_nhds (x := (1:ℝ))).add hg).sub hz

end KovacsNagy
end

section
namespace KovacsNagy
abbrev Word (k : ℕ) := Local.Vertex k → Bool
end KovacsNagy
end

section
open Set Filter Function MeasureTheory ProbabilityTheory Topology
namespace KovacsNagy.CGS

noncomputable def atom {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) (x : X) : ℝ :=
  (μ : Measure X).real {x}

theorem atom_continuous {X : Type*} [Fintype X] [MeasurableSpace X] [TopologicalSpace X]
    [DiscreteTopology X] [BorelSpace X] (x : X) :
    Continuous (fun μ : ProbabilityMeasure X => atom μ x) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  have h := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto (tendsto_id (x := 𝓝 μ)) (isClopen_discrete ({x} : Set X))
  exact_mod_cast (NNReal.continuous_coe.tendsto _).comp h

theorem false_mass (μ : ProbabilityMeasure Bool) : atom μ false = 1-atom μ true := by
  have h : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
  unfold atom
  rw [h,measureReal_compl (measurableSet_singleton true),probReal_univ]

noncomputable def yes (μ : ProbabilityMeasure Bool) : unitInterval :=
  ⟨atom μ true,measureReal_nonneg,by exact measureReal_le_one⟩

theorem atom_colour (m : Domain → ProbabilityMeasure Bool) (b : Bool) (x : Domain) :
    atom (m x) b = colour (fun z => (yes (m z) : ℝ)) b x := by
  cases b
  · exact false_mass _
  · rfl

end KovacsNagy.CGS
end

section
open Set Function Filter Topology MeasureTheory
namespace KovacsNagy.CGS
open Local

noncomputable local instance (k : ℕ) : DecidableEq (Vertex k) := Classical.decEq _

section
variable {X : Type*} [Fintype X] [MeasurableSpace X] [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X]

noncomputable def weighted (p : X → ℝ) (hn : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) : ProbabilityMeasure X := by
  refine ⟨∑ x, ENNReal.ofReal (p x) • Measure.dirac x,⟨?_⟩⟩
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun x _ => hn x),h1,ENNReal.ofReal_one]

theorem atom_weighted (p : X → ℝ) (hn h1) (x : X) : atom (weighted p hn h1) x = p x := by
  classical
  change ((∑ i : X, ENNReal.ofReal (p i) • Measure.dirac i) {x}).toReal = _
  rw [Measure.finsetSum_apply]
  simp [Measure.smul_apply,Measure.dirac_apply',Set.indicator,smul_eq_mul,hn]

theorem weak_iff_atoms {ν : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ x, Tendsto (fun n => atom (ν n) x) atTop (𝓝 (atom μ x)) := by
  constructor
  · exact fun h x => ((atom_continuous x).tendsto μ).comp h
  · intro h
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have eq (v : ProbabilityMeasure X) : (∫ x, f x ∂(v : Measure X)) = ∑ x, atom v x * f x :=
      integral_fintype (μ := (v : Measure X)) (f.integrable (μ := (v : Measure X)))
    simpa only [eq] using tendsto_finsetSum Finset.univ (fun x _ => (h x).mul_const (f x))

end

noncomputable def empirical {n : ℕ} (k : ℕ) (A : Finset (Space n)) : ProbabilityMeasure (Word k) :=
  weighted (frequency A) (fun _ => by unfold frequency; positivity) (by
    rw [← event_sum]
    simp [eventFrequency,Fintype.card_ne_zero])

def WeakInput (A : (n : ℕ) → Finset (Space n)) : Prop :=
  ∀ k, ∃ ν : ProbabilityMeasure (Word k), Tendsto (fun n => empirical k (A n)) atTop (𝓝 ν)

theorem input_iff (A : (n : ℕ) → Finset (Space n)) : WeakInput A ↔
    ∀ k (E : Finset (Word k)), ∃ l : ℝ, Tendsto (fun n => eventFrequency (A n) E) atTop (𝓝 l) := by
  classical
  constructor
  · intro h k E
    obtain ⟨ν,hν⟩ := h k
    refine ⟨∑ w ∈ E, atom ν w,?_⟩
    simp only [event_sum]
    have hh := weak_iff_atoms.mp hν
    exact tendsto_finsetSum _ fun w _ => by simpa only [empirical,atom_weighted] using hh w
  · intro h k
    have hh (w : Word k) := h k {w}
    simp only [event_sum,Finset.sum_singleton] at hh
    choose p hp using hh
    have hn (w) : 0 ≤ p w := ge_of_tendsto' (hp w) (fun _ => by unfold frequency; positivity)
    have hs : ∑ w, p w = 1 := by
      apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun w _ => hp w))
      have eq (n) : ∑ w : Word k, frequency (A n) w = 1 := by
        rw [← event_sum]; simp [eventFrequency,Fintype.card_ne_zero]
      simpa only [eq] using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
    exact ⟨weighted p hn hs,weak_iff_atoms.mpr (fun w => by simpa only [empirical,atom_weighted] using hp w)⟩

end KovacsNagy.CGS
end

section
open Set Function Filter Topology MeasureTheory
namespace KovacsNagy.CGS
open Local

noncomputable local instance (k : ℕ) : DecidableEq (Vertex k) := Classical.decEq _

noncomputable def conditionalLaw (m : Domain → ProbabilityMeasure Bool) (k : ℕ) (c : infiniteGroup) :
    ProbabilityMeasure (Word k) :=
  ⟨Measure.pi (fun i : Vertex k => (m (c.val (axes k i)) : Measure Bool)),inferInstance⟩

theorem product_atom (m : Domain → ProbabilityMeasure Bool) {k : ℕ} (c : infiniteGroup) (w : Word k) :
    atom (conditionalLaw m k c) w = ∏ i, atom (m (c.val (axes k i))) (w i) := by
  change (Measure.pi _ {w}).toReal = _
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

theorem integral_atom (m : Domain → ProbabilityMeasure Bool) {k : ℕ} (w : Word k) :
    (∫ c : infiniteGroup, atom (conditionalLaw m k c) w ∂haarProb infiniteGroup) =
      infiniteStatistic (fun z => (yes (m z) : ℝ)) w := by
  simp only [product_atom,atom_colour,infiniteStatistic]

end KovacsNagy.CGS
end

section
open Set Function Filter Topology MeasureTheory
namespace KovacsNagy.CGS
open Local

noncomputable local instance (k : ℕ) : DecidableEq (Vertex k) := Classical.decEq _

def view {I J : Type*} (e : I ↪ J) (w : J → Bool) : I → Bool := w ∘ e

theorem view_continuous {I J : Type*} (e : I ↪ J) : Continuous (view e) :=
  continuous_pi fun i => continuous_apply (e i)


noncomputable def marginal {I : Type} [Fintype I] {k : ℕ} (e : I ↪ Vertex k)
    (ν : ProbabilityMeasure (Word k)) : ProbabilityMeasure (I → Bool) :=
  ν.map (view_continuous e).measurable.aemeasurable

end KovacsNagy.CGS
end

section
open Set Function Filter Topology MeasureTheory
namespace KovacsNagy.CGS
open Local

noncomputable local instance (k : ℕ) : DecidableEq (Vertex k) := Classical.decEq _
noncomputable def black {n : ℕ} (f : Space n → Bool) : Finset (Space n) :=
  Finset.univ.filter (fun x => f x = true)

def PartialInput (A : (n : ℕ) → Finset (Space n)) : Prop :=
  ∀ k (I : Type) [Fintype I] (e : I ↪ Vertex k), ∃ ν : ProbabilityMeasure (I → Bool),
    Tendsto (fun n => marginal e (empirical k (A n))) atTop (𝓝 ν)

theorem marginal_id {k : ℕ} (ν : ProbabilityMeasure (Word k)) :
    marginal (Function.Embedding.refl (Vertex k)) ν = ν := by
  apply Subtype.ext
  change (ν : Measure (Word k)).map id = (ν : Measure (Word k))
  exact Measure.map_id

theorem partial_iff_full_input (A : (n : ℕ) → Finset (Space n)) : PartialInput A ↔ WeakInput A := by
  constructor
  · intro h k
    simpa only [marginal_id] using h k (Vertex k) (Function.Embedding.refl _)
  · intro h k I _ e
    obtain ⟨ν,hν⟩ := h k
    exact ⟨marginal e ν,((ProbabilityMeasure.continuous_map (view_continuous e)).tendsto _).comp hν⟩

noncomputable def productOn {k : ℕ} {I : Type} [Fintype I] (e : I ↪ Vertex k)
    (m : Domain → ProbabilityMeasure Bool) (c : infiniteGroup) : Measure (I → Bool) :=
  Measure.pi (fun i => (m (c.val (axes k (e i))) : Measure Bool))


def SourceBoolean : Prop := ∀ f : (n : ℕ) → Space n → Bool,
  PartialInput (fun n => black (f n)) →
  ∃ m : Domain → ProbabilityMeasure Bool, Measurable[_,borel (ProbabilityMeasure Bool)] m ∧
    ∀ k (I : Type) [Fintype I] (e : I ↪ Vertex k), ∃ ν : ProbabilityMeasure (I → Bool),
      Tendsto (fun n => marginal e (empirical k (black (f n)))) atTop (𝓝 ν) ∧
      ∀ E : Finset (I → Bool), (ν : Measure (I → Bool)).real (E : Set (I → Bool)) =
        ∫ c : infiniteGroup, (productOn e m c).real (E : Set (I → Bool)) ∂haarProb infiniteGroup


theorem kovacs_nagy_of_source (H : SourceBoolean) (k t : ℕ) (ht : t ≤ 2^k) :
    Tendsto (fun n => rho n k t) atTop (𝓝 1) := by
  apply rho_tends_to_one _ k t ht
  apply CGS_of_limit_domain
  intro A h
  classical
  let : MeasurableSpace (ProbabilityMeasure Bool) := borel _
  let : BorelSpace (ProbabilityMeasure Bool) := ⟨rfl⟩
  let f (n : ℕ) (x : Space n) := decide (x ∈ A n)
  have he (n) : black (f n) = A n := by ext; simp [f,black]
  obtain ⟨m,hm,hw⟩ := H f (by simpa only [he] using (partial_iff_full_input A).mpr ((input_iff A).mpr h))
  refine ⟨fun x => (yes (m x) : ℝ), (atom_continuous true).measurable.comp hm, fun x => (yes (m x)).prop, ?_⟩
  intro r w
  obtain ⟨ν,hν,hE⟩ := hw r (Vertex r) (Function.Embedding.refl _)
  simp only [he,marginal_id] at hν
  have limit := weak_iff_atoms.mp hν w
  have mass := hE {w}
  rw [Finset.coe_singleton] at mass
  change atom ν w = ∫ c : infiniteGroup, atom (conditionalLaw m r c) w ∂haarProb infiniteGroup at mass
  simpa only [empirical,atom_weighted,mass,integral_atom] using limit
end KovacsNagy.CGS
end
