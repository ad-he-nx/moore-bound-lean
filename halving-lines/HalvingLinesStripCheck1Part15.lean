module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk120 : stripCertificateChunkCheck30 1 stripCertificate1 30720 = true := by
  decide +kernel

theorem stripCertificate1_chunk121 : stripCertificateChunkCheck30 1 stripCertificate1 30976 = true := by
  decide +kernel

theorem stripCertificate1_chunk122 : stripCertificateChunkCheck30 1 stripCertificate1 31232 = true := by
  decide +kernel

theorem stripCertificate1_chunk123 : stripCertificateChunkCheck30 1 stripCertificate1 31488 = true := by
  decide +kernel

theorem stripCertificate1_chunk124 : stripCertificateChunkCheck30 1 stripCertificate1 31744 = true := by
  decide +kernel

theorem stripCertificate1_chunk125 : stripCertificateChunkCheck30 1 stripCertificate1 32000 = true := by
  decide +kernel

theorem stripCertificate1_chunk126 : stripCertificateChunkCheck30 1 stripCertificate1 32256 = true := by
  decide +kernel

theorem stripCertificate1_chunk127 : stripCertificateChunkCheck30 1 stripCertificate1 32512 = true := by
  decide +kernel

end HalvingLines
