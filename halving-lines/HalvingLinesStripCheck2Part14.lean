module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk112 : stripCertificateChunkCheck30 2 stripCertificate2 28672 = true := by
  decide +kernel

theorem stripCertificate2_chunk113 : stripCertificateChunkCheck30 2 stripCertificate2 28928 = true := by
  decide +kernel

theorem stripCertificate2_chunk114 : stripCertificateChunkCheck30 2 stripCertificate2 29184 = true := by
  decide +kernel

theorem stripCertificate2_chunk115 : stripCertificateChunkCheck30 2 stripCertificate2 29440 = true := by
  decide +kernel

theorem stripCertificate2_chunk116 : stripCertificateChunkCheck30 2 stripCertificate2 29696 = true := by
  decide +kernel

theorem stripCertificate2_chunk117 : stripCertificateChunkCheck30 2 stripCertificate2 29952 = true := by
  decide +kernel

theorem stripCertificate2_chunk118 : stripCertificateChunkCheck30 2 stripCertificate2 30208 = true := by
  decide +kernel

theorem stripCertificate2_chunk119 : stripCertificateChunkCheck30 2 stripCertificate2 30464 = true := by
  decide +kernel

end HalvingLines
