module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk128 : stripCertificateChunkCheck30 1 stripCertificate1 32768 = true := by
  decide +kernel

theorem stripCertificate1_chunk129 : stripCertificateChunkCheck30 1 stripCertificate1 33024 = true := by
  decide +kernel

theorem stripCertificate1_chunk130 : stripCertificateChunkCheck30 1 stripCertificate1 33280 = true := by
  decide +kernel

theorem stripCertificate1_chunk131 : stripCertificateChunkCheck30 1 stripCertificate1 33536 = true := by
  decide +kernel

theorem stripCertificate1_chunk132 : stripCertificateChunkCheck30 1 stripCertificate1 33792 = true := by
  decide +kernel

theorem stripCertificate1_chunk133 : stripCertificateChunkCheck30 1 stripCertificate1 34048 = true := by
  decide +kernel

theorem stripCertificate1_chunk134 : stripCertificateChunkCheck30 1 stripCertificate1 34304 = true := by
  decide +kernel

theorem stripCertificate1_chunk135 : stripCertificateChunkCheck30 1 stripCertificate1 34560 = true := by
  decide +kernel

end HalvingLines
